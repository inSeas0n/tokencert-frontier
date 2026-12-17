"""Self-contained TokenIR dataclasses, strict schema validation, and canonical hashing.

Strictly fail-closed: rejects unknown JSON keys (allowing only `_meta`/`toolSummary`
at MCP envelope level), non-finite floats, negative unsigned fields, and integers
beyond IEEE-754 safe bounds (`2^53 - 1`) in untrusted JSON inputs.
"""

from __future__ import annotations

import hashlib
import json
import math
from dataclasses import dataclass, field
from typing import Any

MAX_SAFE_JSON_INT = (1 << 53) - 1


class SchemaValidationError(ValueError):
    """Raised when an untrusted JSON certificate or request violates strict TokenIR schema."""


def _require_keys(
    obj: Any,
    required: set[str],
    optional: set[str] | None = None,
    ctx: str = "object",
) -> dict[str, Any]:
    if not isinstance(obj, dict):
        raise SchemaValidationError(f"{ctx}: expected dict, got {type(obj).__name__}")
    allowed = required | (optional or set())
    unknown = set(obj.keys()) - allowed
    if unknown:
        raise SchemaValidationError(f"{ctx}: unknown keys rejected fail-closed: {sorted(unknown)}")
    missing = required - set(obj.keys())
    if missing:
        raise SchemaValidationError(f"{ctx}: missing required keys: {sorted(missing)}")
    return obj


def _require_nat(val: Any, ctx: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise SchemaValidationError(f"{ctx}: expected non-negative int, got {type(val).__name__}")
    if val < 0 or val > MAX_SAFE_JSON_INT:
        raise SchemaValidationError(f"{ctx}: integer out of safe bounds [0, 2^53-1]: {val}")
    return val


def _require_bool(val: Any, ctx: str) -> bool:
    if not isinstance(val, bool):
        raise SchemaValidationError(f"{ctx}: expected bool, got {type(val).__name__}")
    return val


def _require_nat_list(val: Any, ctx: str) -> tuple[int, ...]:
    if not isinstance(val, list):
        raise SchemaValidationError(f"{ctx}: expected list, got {type(val).__name__}")
    return tuple(_require_nat(x, f"{ctx}[{i}]") for i, x in enumerate(val))


def check_no_nonfinite_floats(obj: Any, ctx: str = "payload") -> None:
    """Recursively reject NaN / +/-Inf floats fail-closed."""
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise SchemaValidationError(f"{ctx}: non-finite float rejected: {obj}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            check_no_nonfinite_floats(v, f"{ctx}.{k}")
    elif isinstance(obj, list | tuple):
        for idx, item in enumerate(obj):
            check_no_nonfinite_floats(item, f"{ctx}[{idx}]")


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 canonical JSON serialization."""
    check_no_nonfinite_floats(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def canonical_sha256_hex(obj: Any) -> str:
    """Compute SHA-256 hex digest of canonical JSON representation."""
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


@dataclass(frozen=True)
class MergeRule:
    left: tuple[int, ...]
    right: tuple[int, ...]

    @classmethod
    def from_dict(cls, data: Any, ctx: str = "MergeRule") -> MergeRule:
        d = _require_keys(data, {"left", "right"}, ctx=ctx)
        return cls(
            left=_require_nat_list(d["left"], f"{ctx}.left"),
            right=_require_nat_list(d["right"], f"{ctx}.right"),
        )

    def to_dict(self) -> dict[str, list[int]]:
        return {"left": list(self.left), "right": list(self.right)}


@dataclass(frozen=True)
class BPEDictionary:
    rules: tuple[MergeRule, ...]
    name: str = "unnamed"

    @classmethod
    def from_str_merges(cls, merges: list[tuple[str, str]], name: str = "unnamed") -> BPEDictionary:
        rules = tuple(
            MergeRule(
                left=tuple(ord(c) for c in u),
                right=tuple(ord(c) for c in v),
            )
            for u, v in merges
        )
        return cls(rules=rules, name=name)

    @classmethod
    def from_list(cls, data: Any, name: str = "unnamed", ctx: str = "dict") -> BPEDictionary:
        if not isinstance(data, list):
            raise SchemaValidationError(f"{ctx}: expected list of rules")
        return cls(
            rules=tuple(MergeRule.from_dict(r, f"{ctx}[{i}]") for i, r in enumerate(data)),
            name=name,
        )

    def to_list(self) -> list[dict[str, list[int]]]:
        return [r.to_dict() for r in self.rules]


@dataclass(frozen=True)
class ProductEdge:
    src: int
    dst: int


@dataclass(frozen=True)
class ProductAutomaton:
    num_states: int
    edges: tuple[ProductEdge, ...]

    @classmethod
    def from_dict(cls, data: Any, ctx: str = "pa") -> ProductAutomaton:
        d = _require_keys(data, {"num_states", "edges"}, ctx=ctx)
        ns = _require_nat(d["num_states"], f"{ctx}.num_states")
        raw_edges = d["edges"]
        if not isinstance(raw_edges, list):
            raise SchemaValidationError(f"{ctx}.edges: expected list")
        edges: list[ProductEdge] = []
        for idx, e in enumerate(raw_edges):
            if not isinstance(e, list) or len(e) != 2:
                raise SchemaValidationError(f"{ctx}.edges[{idx}]: expected [src, dst]")
            edges.append(
                ProductEdge(
                    src=_require_nat(e[0], f"{ctx}.edges[{idx}][0]"),
                    dst=_require_nat(e[1], f"{ctx}.edges[{idx}][1]"),
                )
            )
        return cls(num_states=ns, edges=tuple(edges))

    def to_dict(self) -> dict[str, Any]:
        return {
            "num_states": self.num_states,
            "edges": [[e.src, e.dst] for e in self.edges],
        }


@dataclass(frozen=True)
class CycleWitness:
    states: tuple[int, ...]


@dataclass(frozen=True)
class RadiusCertMode:
    kind: str  # "finite_dag" | "infinite_self_pair" | "infinite_cycle"
    r_l: int = 0
    r_r: int = 0
    window_a: int = 0
    window_b: int = 0
    pa: ProductAutomaton | None = None
    ranks: tuple[int, ...] = ()
    self_tok: tuple[int, ...] = ()
    cycle_states: tuple[int, ...] = ()

    @classmethod
    def from_dict(cls, data: Any, ctx: str = "radius_mode") -> RadiusCertMode:
        if not isinstance(data, dict) or "kind" not in data:
            raise SchemaValidationError(f"{ctx}: expected dict with 'kind'")
        kind = data["kind"]
        if kind == "finite_dag":
            d = _require_keys(
                data,
                {"kind", "r_l", "r_r", "window_a", "window_b", "pa", "ranks"},
                ctx=ctx,
            )
            return cls(
                kind="finite_dag",
                r_l=_require_nat(d["r_l"], f"{ctx}.r_l"),
                r_r=_require_nat(d["r_r"], f"{ctx}.r_r"),
                window_a=_require_nat(d["window_a"], f"{ctx}.window_a"),
                window_b=_require_nat(d["window_b"], f"{ctx}.window_b"),
                pa=ProductAutomaton.from_dict(d["pa"], f"{ctx}.pa"),
                ranks=_require_nat_list(d["ranks"], f"{ctx}.ranks"),
            )
        if kind == "infinite_self_pair":
            d = _require_keys(data, {"kind", "self_tok"}, ctx=ctx)
            return cls(
                kind="infinite_self_pair",
                self_tok=_require_nat_list(d["self_tok"], f"{ctx}.self_tok"),
            )
        if kind == "infinite_cycle":
            d = _require_keys(data, {"kind", "pa", "cycle_states"}, ctx=ctx)
            return cls(
                kind="infinite_cycle",
                pa=ProductAutomaton.from_dict(d["pa"], f"{ctx}.pa"),
                cycle_states=_require_nat_list(d["cycle_states"], f"{ctx}.cycle_states"),
            )
        raise SchemaValidationError(f"{ctx}.kind: unknown radius mode {kind!r}")

    def to_dict(self) -> dict[str, Any]:
        if self.kind == "finite_dag":
            assert self.pa is not None
            return {
                "kind": "finite_dag",
                "r_l": self.r_l,
                "r_r": self.r_r,
                "window_a": self.window_a,
                "window_b": self.window_b,
                "pa": self.pa.to_dict(),
                "ranks": list(self.ranks),
            }
        if self.kind == "infinite_self_pair":
            return {"kind": "infinite_self_pair", "self_tok": list(self.self_tok)}
        if self.kind == "infinite_cycle":
            assert self.pa is not None
            return {
                "kind": "infinite_cycle",
                "pa": self.pa.to_dict(),
                "cycle_states": list(self.cycle_states),
            }
        raise SchemaValidationError(f"Unknown kind: {self.kind}")


@dataclass(frozen=True)
class RatPair:
    num: int
    den: int

    @classmethod
    def from_list(cls, data: Any, ctx: str = "rat") -> RatPair:
        if not isinstance(data, list) or len(data) != 2:
            raise SchemaValidationError(f"{ctx}: expected [num, den]")
        return cls(num=_require_nat(data[0], f"{ctx}[0]"), den=_require_nat(data[1], f"{ctx}[1]"))

    def to_list(self) -> list[int]:
        return [self.num, self.den]


@dataclass(frozen=True)
class ConstrainedDecodingCert:
    ground_truth_in_c: bool
    p_star: RatPair
    step_masses: tuple[RatPair, ...]

    @classmethod
    def from_dict(cls, data: Any, ctx: str = "cd_cert") -> ConstrainedDecodingCert:
        d = _require_keys(data, {"ground_truth_in_c", "p_star", "step_masses"}, ctx=ctx)
        raw_steps = d["step_masses"]
        if not isinstance(raw_steps, list):
            raise SchemaValidationError(f"{ctx}.step_masses: expected list")
        return cls(
            ground_truth_in_c=_require_bool(d["ground_truth_in_c"], f"{ctx}.ground_truth_in_c"),
            p_star=RatPair.from_list(d["p_star"], f"{ctx}.p_star"),
            step_masses=tuple(
                RatPair.from_list(s, f"{ctx}.step_masses[{i}]") for i, s in enumerate(raw_steps)
            ),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "ground_truth_in_c": self.ground_truth_in_c,
            "p_star": self.p_star.to_list(),
            "step_masses": [s.to_list() for s in self.step_masses],
        }


@dataclass(frozen=True)
class GADCert:
    branch_a_valid: RatPair
    branch_b_valid: RatPair
    claimed_branch_a: RatPair

    @classmethod
    def from_dict(cls, data: Any, ctx: str = "gad_cert") -> GADCert:
        d = _require_keys(data, {"branch_a_valid", "branch_b_valid", "claimed_branch_a"}, ctx=ctx)
        return cls(
            branch_a_valid=RatPair.from_list(d["branch_a_valid"], f"{ctx}.branch_a_valid"),
            branch_b_valid=RatPair.from_list(d["branch_b_valid"], f"{ctx}.branch_b_valid"),
            claimed_branch_a=RatPair.from_list(d["claimed_branch_a"], f"{ctx}.claimed_branch_a"),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "branch_a_valid": self.branch_a_valid.to_list(),
            "branch_b_valid": self.branch_b_valid.to_list(),
            "claimed_branch_a": self.claimed_branch_a.to_list(),
        }


@dataclass(frozen=True)
class GuardInterval:
    lo: int
    hi: int

    @property
    def is_valid(self) -> bool:
        return self.lo <= self.hi

    @property
    def card(self) -> int:
        return (self.hi - self.lo + 1) if self.lo <= self.hi else 0

    def disjoint(self, other: GuardInterval) -> bool:
        return self.hi < other.lo or other.hi < self.lo

    def overlap_card(self, other: GuardInterval) -> int:
        lo = max(self.lo, other.lo)
        hi = min(self.hi, other.hi)
        return (hi - lo + 1) if lo <= hi else 0

    @classmethod
    def from_list(cls, data: Any, ctx: str = "guard") -> GuardInterval:
        if not isinstance(data, list) or len(data) != 2:
            raise SchemaValidationError(f"{ctx}: expected [lo, hi]")
        return cls(lo=_require_nat(data[0], f"{ctx}[0]"), hi=_require_nat(data[1], f"{ctx}[1]"))

    def to_list(self) -> list[int]:
        return [self.lo, self.hi]


@dataclass(frozen=True)
class SymGuardCert:
    guards: tuple[GuardInterval, ...]
    claimed_total: int
    fpras_est: int
    eps_num: int
    eps_den: int

    @classmethod
    def from_dict(cls, data: Any, ctx: str = "sym_cert") -> SymGuardCert:
        d = _require_keys(
            data,
            {"guards", "claimed_total", "fpras_est", "eps_num", "eps_den"},
            ctx=ctx,
        )
        raw_guards = d["guards"]
        if not isinstance(raw_guards, list):
            raise SchemaValidationError(f"{ctx}.guards: expected list")
        return cls(
            guards=tuple(
                GuardInterval.from_list(g, f"{ctx}.guards[{i}]") for i, g in enumerate(raw_guards)
            ),
            claimed_total=_require_nat(d["claimed_total"], f"{ctx}.claimed_total"),
            fpras_est=_require_nat(d["fpras_est"], f"{ctx}.fpras_est"),
            eps_num=_require_nat(d["eps_num"], f"{ctx}.eps_num"),
            eps_den=_require_nat(d["eps_den"], f"{ctx}.eps_den"),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "guards": [g.to_list() for g in self.guards],
            "claimed_total": self.claimed_total,
            "fpras_est": self.fpras_est,
            "eps_num": self.eps_num,
            "eps_den": self.eps_den,
        }


@dataclass(frozen=True)
class DRedMeta:
    entry_epoch: int
    live_epoch: int
    deps: tuple[int, ...]
    dirty: tuple[int, ...]

    @classmethod
    def from_dict(cls, data: Any, ctx: str = "dred") -> DRedMeta:
        d = _require_keys(data, {"entry_epoch", "live_epoch", "deps", "dirty"}, ctx=ctx)
        return cls(
            entry_epoch=_require_nat(d["entry_epoch"], f"{ctx}.entry_epoch"),
            live_epoch=_require_nat(d["live_epoch"], f"{ctx}.live_epoch"),
            deps=_require_nat_list(d["deps"], f"{ctx}.deps"),
            dirty=_require_nat_list(d["dirty"], f"{ctx}.dirty"),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "entry_epoch": self.entry_epoch,
            "live_epoch": self.live_epoch,
            "deps": list(self.deps),
            "dirty": list(self.dirty),
        }


@dataclass(frozen=True)
class TokenCert:
    dictionary: BPEDictionary
    radius_mode: RadiusCertMode
    splice_left: tuple[int, ...]
    splice_right: tuple[int, ...]
    cd_cert: ConstrainedDecodingCert
    gad_cert: GADCert
    sym_cert: SymGuardCert
    dred: DRedMeta
    cert_id: str = "cert"
    digest_sha256: str | None = None

    @classmethod
    def from_dict(cls, data: Any, ctx: str = "TokenCert") -> TokenCert:
        check_no_nonfinite_floats(data, ctx)
        d = _require_keys(
            data,
            {
                "dict",
                "radius_mode",
                "splice_left",
                "splice_right",
                "cd_cert",
                "gad_cert",
                "sym_cert",
                "dred",
            },
            optional={"id", "digest_sha256", "expected"},
            ctx=ctx,
        )
        cid = d.get("id", "cert")
        if not isinstance(cid, str):
            raise SchemaValidationError(f"{ctx}.id: expected str")
        digest = d.get("digest_sha256")
        if digest is not None and not isinstance(digest, str):
            raise SchemaValidationError(f"{ctx}.digest_sha256: expected str or None")
        return cls(
            dictionary=BPEDictionary.from_list(d["dict"], name=cid, ctx=f"{ctx}.dict"),
            radius_mode=RadiusCertMode.from_dict(d["radius_mode"], f"{ctx}.radius_mode"),
            splice_left=_require_nat_list(d["splice_left"], f"{ctx}.splice_left"),
            splice_right=_require_nat_list(d["splice_right"], f"{ctx}.splice_right"),
            cd_cert=ConstrainedDecodingCert.from_dict(d["cd_cert"], f"{ctx}.cd_cert"),
            gad_cert=GADCert.from_dict(d["gad_cert"], f"{ctx}.gad_cert"),
            sym_cert=SymGuardCert.from_dict(d["sym_cert"], f"{ctx}.sym_cert"),
            dred=DRedMeta.from_dict(d["dred"], f"{ctx}.dred"),
            cert_id=cid,
            digest_sha256=digest,
        )

    def canonical_payload(self) -> dict[str, Any]:
        return {
            "id": self.cert_id,
            "dict": self.dictionary.to_list(),
            "radius_mode": self.radius_mode.to_dict(),
            "splice_left": list(self.splice_left),
            "splice_right": list(self.splice_right),
            "cd_cert": self.cd_cert.to_dict(),
            "gad_cert": self.gad_cert.to_dict(),
            "sym_cert": self.sym_cert.to_dict(),
            "dred": self.dred.to_dict(),
        }

    def compute_digest(self) -> str:
        return canonical_sha256_hex(self.canonical_payload())

    def with_digest(self) -> TokenCert:
        return TokenCert(
            dictionary=self.dictionary,
            radius_mode=self.radius_mode,
            splice_left=self.splice_left,
            splice_right=self.splice_right,
            cd_cert=self.cd_cert,
            gad_cert=self.gad_cert,
            sym_cert=self.sym_cert,
            dred=self.dred,
            cert_id=self.cert_id,
            digest_sha256=self.compute_digest(),
        )


@dataclass(frozen=True)
class CutPlan:
    text_len: int
    cut_positions: tuple[int, ...]
    window_width: int | None
    all_cuts_certified: bool
    barrier_symbols: tuple[int, ...] = ()


@dataclass(frozen=True)
class GrammarDFA:
    start_state: int
    accept_states: frozenset[int]
    transitions: dict[tuple[int, str], int] = field(default_factory=dict)

    def step(self, state: int, token: str) -> int | None:
        return self.transitions.get((state, token))


@dataclass(frozen=True)
class SymTransition:
    src: int
    dst: int
    guard: GuardInterval


@dataclass(frozen=True)
class SymNFA:
    num_states: int
    start_state: int
    accept_states: frozenset[int]
    transitions: tuple[SymTransition, ...]
