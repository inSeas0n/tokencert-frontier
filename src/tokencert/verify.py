"""4-Way Semantic-Fidelity Differential Verifier.

Verifies 100% bit-for-bit parity across 4 independent layers:
  1. Pure-Init Lean 4.37.0 emitted `artifacts/golden_vectors.json` (+ `.sha256`)
  2. Compiled zero-dependency C++20 / AVX-512F DLL (`artifacts/build/tokencert_core.dll`)
  3. Zero-TCB Pure-Python certificate checker mirror (`tokencert.checker`)
  4. Live BPE Streaming Prepend-Fuzzer & Exact Grammar-Tree Rejection Sampler (`tokencert.oracle_fuzzer`)
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from tokencert.bpe_engine import (
    bpe_encode_syms,
    has_self_pair_rule,
    internal_boundaries,
    is_certified_cut,
)
from tokencert.checker import (
    check_dred_reuse,
    check_gad_cert,
    check_non_degradation,
    check_product_dag_rank,
    check_radius_mode,
    check_sym_guard_cert,
    check_token_cert,
)
from tokencert.gad_verifier import build_bug4b_tree
from tokencert.ir import BPEDictionary, ProductAutomaton, TokenCert
from tokencert.native_bridge import NativeTokenCertCore, get_native_core
from tokencert.oracle_fuzzer import (
    fuzz_certified_cuts,
    sample_grammar_tree_oracle,
    verify_self_pair_disjoint_ripple,
)


def default_golden_dir() -> Path:
    return Path(__file__).resolve().parents[2] / "artifacts"


@dataclass(frozen=True)
class FourWayParityReport:
    passed: bool
    schema_version: str
    lean_version: str
    sha256_file_match: bool
    sha256_vectors_checked: int
    bpe_vectors_checked: int
    selfpair_vectors_checked: int
    product_dag_vectors_checked: int
    token_cert_vectors_checked: int
    fuzzer_certified_cuts_tested: int
    fuzzer_certified_desyncs: int
    gad_rejection_max_err: float
    gad_local_bias_ratio: float
    avx512f_active: bool
    mismatches: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def verify_golden_vectors_four_way(
    golden_json_path: Path | None = None,
    golden_sha_path: Path | None = None,
    native: NativeTokenCertCore | None = None,
) -> FourWayParityReport:
    """Execute full 4-way semantic-fidelity verification against Lean 4.37.0 golden vectors."""
    art_dir = default_golden_dir()
    json_path = golden_json_path or (art_dir / "golden_vectors.json")
    sha_path = golden_sha_path or (art_dir / "golden_vectors.sha256")
    core = native or get_native_core()

    mismatches: list[str] = []
    raw_bytes = json_path.read_bytes()
    py_file_sha = hashlib.sha256(raw_bytes).hexdigest()
    cpp_file_sha = core.sha256_hex(raw_bytes)
    lean_file_sha = sha_path.read_text(encoding="utf-8").strip().split()[0].lower()

    sha_file_match = (py_file_sha == cpp_file_sha) and (py_file_sha == lean_file_sha)
    if not sha_file_match:
        mismatches.append(
            f"golden_file_sha_mismatch: lean={lean_file_sha} py={py_file_sha} cpp={cpp_file_sha}"
        )

    data = json.loads(raw_bytes.decode("utf-8"))

    # 1. SHA-256 test vectors (Lean == C++20 == Python)
    sha_vecs = data["sha256_vectors"]
    for sv in sha_vecs:
        b = sv["input"].encode("utf-8")
        exp = sv["sha256"]
        got_py = hashlib.sha256(b).hexdigest()
        got_cpp = core.sha256_hex(b)
        if not (got_py == exp and got_cpp == exp):
            mismatches.append(f"sha256_vec[{sv['input']!r}]: lean={exp} py={got_py} cpp={got_cpp}")

    # 2. BPE & cut-splicing vectors (Lean == C++20 == Python == Live Splice)
    bpe_vecs = data["bpe_vectors"]
    for bv in bpe_vecs:
        vid = bv["id"]
        d = BPEDictionary.from_list(bv["dict"], name=vid)
        x = tuple(bv["x"])
        y = tuple(bv["y"])
        exp = bv["expected"]

        sp_py = has_self_pair_rule(d)
        sp_cpp = core.has_self_pair(d)
        if not (sp_py == exp["has_self_pair"] and sp_cpp == exp["has_self_pair"]):
            mismatches.append(f"bpe[{vid}].has_self_pair")

        enc_x_py = [list(t) for t in bpe_encode_syms(d, x)]
        enc_y_py = [list(t) for t in bpe_encode_syms(d, y)]
        enc_xy_py = [list(t) for t in bpe_encode_syms(d, x + y)]
        enc_x_cpp = [list(t) for t in core.bpe_encode_syms(d, x)]
        enc_y_cpp = [list(t) for t in core.bpe_encode_syms(d, y)]
        enc_xy_cpp = [list(t) for t in core.bpe_encode_syms(d, x + y)]

        if enc_x_py != exp["enc_x"] or enc_x_cpp != exp["enc_x"]:
            mismatches.append(f"bpe[{vid}].enc_x")
        if enc_y_py != exp["enc_y"] or enc_y_cpp != exp["enc_y"]:
            mismatches.append(f"bpe[{vid}].enc_y")
        if enc_xy_py != exp["enc_xy"] or enc_xy_cpp != exp["enc_xy"]:
            mismatches.append(f"bpe[{vid}].enc_xy")

        bounds_py = internal_boundaries(bpe_encode_syms(d, x + y))
        if bounds_py != exp["boundaries_xy"]:
            mismatches.append(f"bpe[{vid}].boundaries_xy")

        cut_py = is_certified_cut(d, x, y)
        cut_cpp = core.is_certified_cut(d, x, y)
        if not (cut_py == exp["is_certified_cut"] and cut_cpp == exp["is_certified_cut"]):
            mismatches.append(f"bpe[{vid}].is_certified_cut")

        splice_eq = (enc_xy_py == enc_x_py + enc_y_py) and (enc_xy_cpp == enc_x_cpp + enc_y_cpp)
        if splice_eq != exp["splice_equal"]:
            mismatches.append(f"bpe[{vid}].splice_equal")
        if cut_py and not splice_eq:
            mismatches.append(f"bpe[{vid}].certified_cut_soundness_violation")

    # 3. Self-pair infinite left-ripple vectors (Lean == Live BPE Self-Pair Oracle)
    sp_vecs = data["selfpair_ripple_vectors"]
    for spv in sp_vecs:
        vid = spv["id"]
        plain, shifted, disj = verify_self_pair_disjoint_ripple(spv["sym"], spv["k"])
        exp = spv["expected"]
        if plain != exp["plain_even_boundaries"]:
            mismatches.append(f"selfpair[{vid}].plain")
        if shifted != exp["shifted_prepended_boundaries"]:
            mismatches.append(f"selfpair[{vid}].shifted")
        if disj != exp["disjoint"]:
            mismatches.append(f"selfpair[{vid}].disjoint")

    # 4. Product-DAG rank vectors (Lean == C++20 AVX-512F == C++20 Scalar == Python)
    dag_vecs = data["product_dag_vectors"]
    for dv in dag_vecs:
        vid = dv["id"]
        pa = ProductAutomaton.from_dict(dv["pa"])
        ranks = tuple(dv["ranks"])
        radius = int(dv["radius"])
        exp_ok = bool(dv["expected_valid"])

        py_ok = check_product_dag_rank(pa, ranks, radius)
        avx_ok, _ = core.check_product_dag_ranks(pa, ranks, radius, use_avx512=True)
        sca_ok, _ = core.check_product_dag_ranks(pa, ranks, radius, use_avx512=False)
        if not (py_ok == exp_ok and avx_ok == exp_ok and sca_ok == exp_ok):
            mismatches.append(
                f"dag[{vid}]: lean={exp_ok} py={py_ok} avx512={avx_ok} scalar={sca_ok}"
            )

    # 5. Unified TokenCert vectors (Lean == C++20 AVX-512F == C++20 Scalar == Python)
    cert_vecs = data["token_cert_vectors"]
    for cv in cert_vecs:
        vid = cv["id"]
        cert = TokenCert.from_dict(cv)
        exp = cv["expected"]

        checks = [
            ("check_token_cert", check_token_cert(cert, verify_digest=False), core.check_token_cert(cert, use_avx512=True, verify_digest=False), core.check_token_cert(cert, use_avx512=False, verify_digest=False)),
            ("check_radius_mode", check_radius_mode(cert.dictionary, cert.radius_mode), core.check_radius_mode(cert, use_avx512=True), core.check_radius_mode(cert, use_avx512=False)),
            ("is_certified_cut", is_certified_cut(cert.dictionary, cert.splice_left, cert.splice_right), core.is_certified_cut(cert.dictionary, cert.splice_left, cert.splice_right), None),
            ("check_non_degradation", check_non_degradation(cert.cd_cert), core.check_non_degradation(cert.cd_cert), None),
            ("check_gad", check_gad_cert(cert.gad_cert), core.check_gad_cert(cert.gad_cert), None),
            ("check_sym_guard", check_sym_guard_cert(cert.sym_cert), core.check_sym_guards(cert.sym_cert), None),
            ("check_dred_reuse", check_dred_reuse(cert.dred), core.check_dred_reuse(cert.dred), None),
            ("has_self_pair", has_self_pair_rule(cert.dictionary), core.has_self_pair(cert.dictionary), None),
        ]
        for field_name, py_v, cpp_avx_v, cpp_sca_v in checks:
            lean_v = bool(exp[field_name])
            if py_v != lean_v or cpp_avx_v != lean_v or (cpp_sca_v is not None and cpp_sca_v != lean_v):
                mismatches.append(
                    f"cert[{vid}].{field_name}: lean={lean_v} py={py_v} avx={cpp_avx_v} sca={cpp_sca_v}"
                )

        enc_join = [list(t) for t in bpe_encode_syms(cert.dictionary, cert.splice_left + cert.splice_right)]
        enc_split = [list(t) for t in bpe_encode_syms(cert.dictionary, cert.splice_left) + bpe_encode_syms(cert.dictionary, cert.splice_right)]
        if enc_join != exp["encoded_join"] or enc_split != exp["encoded_split"]:
            mismatches.append(f"cert[{vid}].splice_encoding")

    # 6. Live 4th Oracle: BPE streaming cut-splice fuzzer + Grammar-Tree GAD rejection sampler
    fuzz_dict = BPEDictionary.from_str_merges([("a", "b"), ("b", "c"), ("ab", "c")], name="fuzz")
    fuzz_rep = fuzz_certified_cuts(fuzz_dict, alphabet=(97, 98, 99, 10), trials=400, seed=202604)
    if fuzz_rep.certified_desyncs != 0:
        mismatches.append(f"fuzzer_certified_desyncs={fuzz_rep.certified_desyncs}")

    gad_sample = sample_grammar_tree_oracle(build_bug4b_tree(), target_valid_samples=12000, seed=202605)
    if gad_sample.max_gad_sample_error > 0.025:
        mismatches.append(f"gad_sample_error_too_high={gad_sample.max_gad_sample_error:.4f}")
    if gad_sample.empirical_local_bias_ratio < 2.7:
        mismatches.append(f"gad_local_bias_not_observed={gad_sample.empirical_local_bias_ratio:.3f}")

    return FourWayParityReport(
        passed=len(mismatches) == 0,
        schema_version=str(data["schema_version"]),
        lean_version=str(data["lean_version"]),
        sha256_file_match=sha_file_match,
        sha256_vectors_checked=len(sha_vecs),
        bpe_vectors_checked=len(bpe_vecs),
        selfpair_vectors_checked=len(sp_vecs),
        product_dag_vectors_checked=len(dag_vecs),
        token_cert_vectors_checked=len(cert_vecs),
        fuzzer_certified_cuts_tested=fuzz_rep.certified_cuts_tested,
        fuzzer_certified_desyncs=fuzz_rep.certified_desyncs,
        gad_rejection_max_err=round(gad_sample.max_gad_sample_error, 6),
        gad_local_bias_ratio=round(gad_sample.empirical_local_bias_ratio, 4),
        avx512f_active=core.has_avx512f(),
        mismatches=tuple(mismatches),
    )
