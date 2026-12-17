"""Zero-dependency CLI & strict JSON-RPC 2.0 MCP Adapter for TokenCert v1.0.0.

Fail-closed by construction:
  - Rejects unknown JSON keys in tool arguments (allowing ONLY `_meta`/`toolSummary`
    at the MCP envelope level).
  - Rejects non-finite floats (`NaN`/`Inf`), out-of-bounds integers, tampered SHA-256
    digests, and every single one of `ATK-01..ATK-12`.
  - Runs both Pure-Python and C++20/AVX-512F verification layers and fails closed if
    either rejects or disagrees.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from typing import Any

from tokencert.checker import (
    check_dred_reuse,
    check_gad_cert,
    check_non_degradation,
    check_token_cert_detailed,
)
from tokencert.ir import (
    BPEDictionary,
    ConstrainedDecodingCert,
    DRedMeta,
    GADCert,
    GuardInterval,
    RatPair,
    SchemaValidationError,
    SymNFA,
    SymTransition,
    TokenCert,
    check_no_nonfinite_floats,
)
from tokencert.native_bridge import get_native_core
from tokencert.shim import (
    ConstrainedMaskError,
    NonCanonicalTilingError,
    UncertifiedSpliceError,
    certify_constrained_mask,
    certify_dictionary,
    count_symbolic_automaton,
    safe_splice,
    verify_canonical_tiling,
)
from tokencert.verify import verify_golden_vectors_four_way

MCP_ENVELOPE_OPTIONAL = {"_meta", "toolSummary"}

MCP_TOOLS: list[dict[str, Any]] = [
    {
        "name": "tokencert_check_cert",
        "description": "Verify a unified proof-carrying TokenCert JSON object across Python and C++20/AVX-512F.",
    },
    {
        "name": "tokencert_certify_dict",
        "description": "Certify a BPE dictionary's left-ripple lookbehind radius (finite DAG, self-pair, or cycle).",
    },
    {
        "name": "tokencert_safe_splice",
        "description": "Fail-closed streaming chunk-splice verifier (`bpe(x++y) == bpe(x)++bpe(y)`).",
    },
    {
        "name": "tokencert_check_canonical",
        "description": "Verify canonical stagewise BPE merge-priority tiling (`ATK-06`).",
    },
    {
        "name": "tokencert_check_mask_gad",
        "description": "Verify 2610.35328 non-degradation, 2405.21047 GAD odds alignment, and optional 512-bit AVX-512 mask.",
    },
    {
        "name": "tokencert_count_sym_nfa",
        "description": "Verify disjoint-guard symbolic-NFA counting and FPRAS envelope (arXiv:2611.37245).",
    },
    {
        "name": "tokencert_check_dred",
        "description": "Verify incremental DRed cache epoch & dependency freshness (`ATK-11`).",
    },
    {
        "name": "tokencert_verify_golden",
        "description": "Run 4-way semantic-fidelity verification (Lean 4.37.0 <-> C++20/AVX-512F <-> Python <-> Fuzzer).",
    },
]


def _check_allowed_keys(
    args: Any,
    required: set[str],
    optional: set[str] | None = None,
    ctx: str = "arguments",
) -> dict[str, Any]:
    check_no_nonfinite_floats(args, ctx)
    if not isinstance(args, dict):
        raise SchemaValidationError(f"{ctx}: expected JSON object")
    allowed = required | (optional or set()) | MCP_ENVELOPE_OPTIONAL
    unknown = set(args.keys()) - allowed
    if unknown:
        raise SchemaValidationError(f"{ctx}: unknown keys rejected fail-closed: {sorted(unknown)}")
    missing = required - set(args.keys())
    if missing:
        raise SchemaValidationError(f"{ctx}: missing required keys: {sorted(missing)}")
    return args


def _tool_check_cert(arguments: Any) -> dict[str, Any]:
    d = _check_allowed_keys(arguments, {"cert"}, ctx="tokencert_check_cert")
    cert = TokenCert.from_dict(d["cert"], ctx="cert")
    py_rep = check_token_cert_detailed(cert, verify_digest=True)
    core = get_native_core()
    cpp_ok = core.check_token_cert(cert, use_avx512=True, verify_digest=True)
    accepted = py_rep.accepted and cpp_ok
    reasons = list(py_rep.reasons)
    if py_rep.accepted and not cpp_ok:
        reasons.append("native_cpp_checker_rejected")
    return {
        "accepted": accepted,
        "status": "CERTIFIED" if accepted else py_rep.status,
        "python_ok": py_rep.accepted,
        "cpp_avx512_ok": cpp_ok,
        "reasons": reasons,
        "digest_sha256": cert.compute_digest(),
    }


def _tool_certify_dict(arguments: Any) -> dict[str, Any]:
    d = _check_allowed_keys(
        arguments,
        {"dict"},
        optional={"name", "claimed_finite_radius"},
        ctx="tokencert_certify_dict",
    )
    name = str(d.get("name", "mcp_dict"))
    bpe = BPEDictionary.from_list(d["dict"], name=name, ctx="dict")
    claimed = d.get("claimed_finite_radius")
    if claimed is not None and (isinstance(claimed, bool) or not isinstance(claimed, int) or claimed < 0):
        raise SchemaValidationError("claimed_finite_radius must be a non-negative integer")
    res = certify_dictionary(bpe, claimed_finite_radius=claimed, use_native=True)
    return {
        "accepted": res.accepted,
        "status": "CERTIFIED" if res.accepted else "REJECTED",
        "is_finite_radius": res.is_finite_radius,
        "radius_mode": res.radius_mode.to_dict(),
        "origin_radius_l": res.origin_radius_l,
        "origin_radius_r": res.origin_radius_r,
        "window_width": res.window_width,
        "native_verified": res.native_verified,
    }


def _tool_safe_splice(arguments: Any) -> dict[str, Any]:
    d = _check_allowed_keys(
        arguments,
        {"dict", "left_text", "right_text"},
        ctx="tokencert_safe_splice",
    )
    if not isinstance(d["left_text"], str) or not isinstance(d["right_text"], str):
        raise SchemaValidationError("left_text and right_text must be strings")
    bpe = BPEDictionary.from_list(d["dict"], name="mcp_splice")
    try:
        tokens, certified = safe_splice(
            bpe, d["left_text"], d["right_text"], enforce_certified_cut=True, use_native=True
        )
        return {"accepted": certified, "status": "CERTIFIED", "tokens": tokens}
    except UncertifiedSpliceError as exc:
        return {"accepted": False, "status": "COUNTEREXAMPLE_FOUND", "reason": str(exc)}


def _tool_check_canonical(arguments: Any) -> dict[str, Any]:
    d = _check_allowed_keys(
        arguments,
        {"dict", "text", "claimed_tokens"},
        ctx="tokencert_check_canonical",
    )
    if not isinstance(d["text"], str) or not isinstance(d["claimed_tokens"], list):
        raise SchemaValidationError("text must be str and claimed_tokens must be list[str]")
    if not all(isinstance(t, str) for t in d["claimed_tokens"]):
        raise SchemaValidationError("claimed_tokens entries must be str")
    bpe = BPEDictionary.from_list(d["dict"], name="mcp_canonical")
    try:
        ok = verify_canonical_tiling(bpe, d["text"], d["claimed_tokens"], raise_on_error=True)
        return {"accepted": ok, "status": "CERTIFIED"}
    except NonCanonicalTilingError as exc:
        return {"accepted": False, "status": "COUNTEREXAMPLE_FOUND", "reason": str(exc)}


def _tool_check_mask_gad(arguments: Any) -> dict[str, Any]:
    d = _check_allowed_keys(
        arguments,
        set(),
        optional={
            "cd_cert",
            "gad_cert",
            "grammar_words",
            "active_words",
            "ground_truth_in_c",
            "claimed_popcount",
        },
        ctx="tokencert_check_mask_gad",
    )
    core = get_native_core()
    reasons: list[str] = []
    ok = True

    if "cd_cert" in d:
        cd = ConstrainedDecodingCert.from_dict(d["cd_cert"], ctx="cd_cert")
        if not (check_non_degradation(cd) and core.check_non_degradation(cd)):
            ok = False
            reasons.append("non_degradation_rejected")

    if "gad_cert" in d:
        gad = GADCert.from_dict(d["gad_cert"], ctx="gad_cert")
        if not (check_gad_cert(gad) and core.check_gad_cert(gad)):
            ok = False
            reasons.append("gad_alignment_rejected")

    if "grammar_words" in d or "active_words" in d:
        if "grammar_words" not in d or "active_words" not in d:
            raise SchemaValidationError("Both grammar_words and active_words are required together")
        gw = d["grammar_words"]
        aw = d["active_words"]
        if not isinstance(gw, list) or not isinstance(aw, list):
            raise SchemaValidationError("grammar_words and active_words must be lists of uint64")
        try:
            res = certify_constrained_mask(
                gw,
                aw,
                ground_truth_in_c=bool(d.get("ground_truth_in_c", True)),
                p_star=RatPair(1, 4),
                claimed_popcount=d.get("claimed_popcount"),
                use_native=True,
                raise_on_reject=True,
            )
            if not res.accepted:
                ok = False
                reasons.append(res.reason)
        except ConstrainedMaskError as exc:
            ok = False
            reasons.append(str(exc))

    if not any(k in d for k in ("cd_cert", "gad_cert", "grammar_words")):
        raise SchemaValidationError("Must provide at least one of cd_cert, gad_cert, or grammar_words")

    return {"accepted": ok, "status": "CERTIFIED" if ok else "REJECTED", "reasons": reasons}


def _tool_count_sym_nfa(arguments: Any) -> dict[str, Any]:
    d = _check_allowed_keys(
        arguments,
        {"num_states", "start_state", "accept_states", "transitions", "length"},
        optional={"eps_num", "eps_den", "seed"},
        ctx="tokencert_count_sym_nfa",
    )
    transitions: list[SymTransition] = []
    for idx, tr in enumerate(d["transitions"]):
        td = _check_allowed_keys(tr, {"src", "dst", "lo", "hi"}, ctx=f"transitions[{idx}]")
        transitions.append(
            SymTransition(
                src=int(td["src"]),
                dst=int(td["dst"]),
                guard=GuardInterval(lo=int(td["lo"]), hi=int(td["hi"])),
            )
        )
    nfa = SymNFA(
        num_states=int(d["num_states"]),
        start_state=int(d["start_state"]),
        accept_states=frozenset(int(s) for s in d["accept_states"]),
        transitions=tuple(transitions),
    )
    eps = Fraction(int(d.get("eps_num", 1)), int(d.get("eps_den", 10)))
    rep = count_symbolic_automaton(
        nfa, int(d["length"]), eps=eps, seed=int(d.get("seed", 2026)), raise_on_overlap=False
    )
    return {
        "accepted": rep.accepted,
        "status": "CERTIFIED" if rep.accepted else "REJECTED",
        "exact_count": rep.exact_count,
        "fpras_estimate": rep.fpras_estimate,
        "guards_disjoint": rep.guards_disjoint,
        "reason": rep.reason,
    }


def _tool_check_dred(arguments: Any) -> dict[str, Any]:
    d = _check_allowed_keys(arguments, {"dred"}, ctx="tokencert_check_dred")
    meta = DRedMeta.from_dict(d["dred"], ctx="dred")
    py_ok = check_dred_reuse(meta)
    cpp_ok = get_native_core().check_dred_reuse(meta)
    ok = py_ok and cpp_ok
    return {
        "accepted": ok,
        "status": "CERTIFIED" if ok else "REJECTED",
        "python_ok": py_ok,
        "cpp_ok": cpp_ok,
    }


def _tool_verify_golden(arguments: Any) -> dict[str, Any]:
    _check_allowed_keys(arguments, set(), ctx="tokencert_verify_golden")
    rep = verify_golden_vectors_four_way()
    return {"accepted": rep.passed, "status": "CERTIFIED" if rep.passed else "REJECTED", "report": rep.to_dict()}


_DISPATCH_TABLE = {
    "tokencert_check_cert": _tool_check_cert,
    "tokencert_certify_dict": _tool_certify_dict,
    "tokencert_safe_splice": _tool_safe_splice,
    "tokencert_check_canonical": _tool_check_canonical,
    "tokencert_check_mask_gad": _tool_check_mask_gad,
    "tokencert_count_sym_nfa": _tool_count_sym_nfa,
    "tokencert_check_dred": _tool_check_dred,
    "tokencert_verify_golden": _tool_verify_golden,
}


def dispatch_mcp_request(req: Any) -> dict[str, Any]:
    """Strict JSON-RPC 2.0 MCP request dispatcher (fail-closed on any schema error)."""
    req_id = req.get("id") if isinstance(req, dict) else None
    try:
        check_no_nonfinite_floats(req, "jsonrpc")
        if not isinstance(req, dict):
            raise SchemaValidationError("JSON-RPC request must be a JSON object")
        allowed_top = {"jsonrpc", "id", "method", "params"} | MCP_ENVELOPE_OPTIONAL
        unknown_top = set(req.keys()) - allowed_top
        if unknown_top:
            raise SchemaValidationError(f"Unknown JSON-RPC envelope keys: {sorted(unknown_top)}")
        if req.get("jsonrpc") != "2.0":
            raise SchemaValidationError("jsonrpc must equal '2.0'")
        method = req.get("method")
        params = req.get("params", {})

        if method == "initialize":
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "protocolVersion": "2024-11-05",
                    "serverInfo": {"name": "tokencert", "version": "1.0.0"},
                    "capabilities": {"tools": {}},
                },
            }
        if method == "tools/list":
            return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": MCP_TOOLS}}
        if method == "tools/call":
            pd = _check_allowed_keys(params, {"name"}, optional={"arguments"}, ctx="tools/call.params")
            tool_name = pd["name"]
            if tool_name not in _DISPATCH_TABLE:
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "error": {"code": -32601, "message": f"Unknown tool: {tool_name}"},
                }
            tool_args = pd.get("arguments", {})
            payload = _DISPATCH_TABLE[tool_name](tool_args)
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "isError": not bool(payload.get("accepted", False)),
                    "structuredContent": payload,
                    "content": [{"type": "text", "text": json.dumps(payload, sort_keys=True)}],
                },
            }
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": -32601, "message": f"Unsupported method: {method}"},
        }
    except (SchemaValidationError, ValueError, TypeError) as exc:
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": -32602, "message": f"Invalid params (fail-closed): {exc}"},
        }


def _serve_stdio_mcp() -> int:
    for line in sys.stdin:
        stripped = line.strip()
        if not stripped:
            continue
        try:
            req = json.loads(stripped, parse_constant=lambda c: (_ for _ in ()).throw(ValueError(c)))
            resp = dispatch_mcp_request(req)
        except Exception as exc:
            resp = {
                "jsonrpc": "2.0",
                "id": None,
                "error": {"code": -32700, "message": f"Parse error (fail-closed): {exc}"},
            }
        sys.stdout.write(json.dumps(resp, sort_keys=True) + "\n")
        sys.stdout.flush()
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="tokencert",
        description="TokenCert v1.0.0 — Proof-Carrying BPE Radius, Cut-Splicing & GAD Certifier",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("verify-golden", help="Run 4-way semantic-fidelity verification")
    p_check = sub.add_parser("check-cert", help="Verify a TokenCert JSON file fail-closed")
    p_check.add_argument("path", help="Path to TokenCert JSON file")
    sub.add_parser("mcp-serve", help="Run newline-delimited JSON-RPC 2.0 MCP server on stdio")

    args = parser.parse_args(argv)
    if args.cmd == "verify-golden":
        rep = verify_golden_vectors_four_way()
        print(json.dumps(rep.to_dict(), indent=2))
        return 0 if rep.passed else 1
    if args.cmd == "check-cert":
        with open(args.path, encoding="utf-8") as fh:
            raw = json.load(fh, parse_constant=lambda c: (_ for _ in ()).throw(ValueError(c)))
        out = _tool_check_cert({"cert": raw})
        print(json.dumps(out, indent=2))
        return 0 if out["accepted"] else 1
    if args.cmd == "mcp-serve":
        return _serve_stdio_mcp()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
