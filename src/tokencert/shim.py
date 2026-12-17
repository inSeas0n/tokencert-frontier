"""Drop-In Integration Shims & Tokenizer Loaders for TokenCert v1.0.0.

Provides fail-closed wrappers for production LLM, RAG, KV-cache, and structured-output
pipelines:
  - `certify_dictionary`: certify finite-DAG radius `R_L` or infinite self-pair / cycle witness
  - `find_cut_points`: locate certified cut boundaries in text / symbol sequences
  - `safe_splice`: fail-closed chunk splicing raising `UncertifiedSpliceError` on unsafe cuts
  - `verify_canonical_tiling`: reject non-canonical BPE tilings (`ATK-06`)
  - `certify_constrained_mask`: 512-bit AVX-512 mask filter + 2610.35328 / BUG4a / ATK-09 gate
  - `count_symbolic_automaton`: 2611.37245 disjoint-guard counting (`BUG5` / `ATK-10` fail-closed)
  - `load_hf_tokenizer_merges` & `load_tiktoken_merges`: standard BPE table loaders
  - Canonical realistic GPT-2 (`#42` self-pair), `cl100k`/`o200k`/`Llama-3` (`#1` self-pair),
    and finite-DAG code tokenizer prefixes for deterministic offline auditing.
"""

from __future__ import annotations

import json
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from tokencert.bpe_engine import (
    ProductAnalysis,
    bpe_encode_text,
    find_barrier_symbols,
    is_canonical_tiling,
    is_certified_cut,
    text_to_syms,
)
from tokencert.bpe_engine import (
    find_cut_points as _find_cut_points_syms,
)
from tokencert.checker import check_non_degradation, check_radius_mode
from tokencert.ir import (
    BPEDictionary,
    ConstrainedDecodingCert,
    MergeRule,
    RadiusCertMode,
    RatPair,
    SymNFA,
)
from tokencert.native_bridge import get_native_core
from tokencert.symbolic_count import (
    OverlappingGuardError,
    SymCountReport,
    fpras_estimate_sym_nfa,
)
from tokencert.synthesizer import synthesize_radius_certificate


class UncertifiedSpliceError(ValueError):
    """Raised fail-closed when chunk splicing violates TC3a (`BUG3` / `ATK-05`)."""


class NonCanonicalTilingError(ValueError):
    """Raised fail-closed when a claimed tokenization skips an earlier merge rule (`ATK-06`)."""


class ConstrainedMaskError(ValueError):
    """Raised fail-closed on dead-end mask (`BUG4a`/`ATK-07`), excluded `Y*` (`ATK-09`), or mask forgery."""


@dataclass(frozen=True)
class DictionaryCertResult:
    name: str
    accepted: bool
    is_finite_radius: bool
    radius_mode: RadiusCertMode
    origin_radius_l: int | None
    origin_radius_r: int | None
    window_width: int | None
    barrier_symbols: tuple[int, ...]
    native_verified: bool
    analysis: ProductAnalysis


def certify_dictionary(
    dictionary: BPEDictionary,
    *,
    claimed_finite_radius: int | None = None,
    use_native: bool = True,
    max_states: int = 2048,
) -> DictionaryCertResult:
    """Certify a BPE dictionary's left-ripple lookbehind radius (finite DAG or infinite witness).

    If `claimed_finite_radius` is provided by an untrusted caller and the dictionary actually
    has an infinite radius (self-pair `ATK-01` or periodic cycle `ATK-02`) or `R_L > claimed`,
    this fails closed with `accepted=False`.
    """
    rm, analysis = synthesize_radius_certificate(dictionary, max_states=max_states)
    py_ok = check_radius_mode(dictionary, rm)
    native_ok = True
    if use_native:
        core = get_native_core()
        if rm.kind == "finite_dag" and rm.pa is not None:
            dag_ok, _ = core.check_product_dag_ranks(rm.pa, rm.ranks, rm.r_l, use_avx512=True)
            win_ok = core.check_cut_window(rm.r_l, rm.r_r, rm.window_a, rm.window_b)
            native_ok = (not core.has_self_pair(dictionary)) and dag_ok and win_ok
        elif rm.kind == "infinite_self_pair":
            native_ok = core.has_self_pair(dictionary)
        elif rm.kind == "infinite_cycle" and rm.pa is not None:
            native_ok = core.check_cycle_witness(rm.pa, rm.cycle_states)
        else:
            native_ok = False

    accepted = py_ok and native_ok
    if claimed_finite_radius is not None and (
        rm.kind != "finite_dag" or rm.r_l > claimed_finite_radius
    ):
        accepted = False

    win_w = (rm.r_l + rm.r_r + 1) if rm.kind == "finite_dag" else None
    return DictionaryCertResult(
        name=dictionary.name,
        accepted=accepted,
        is_finite_radius=(rm.kind == "finite_dag"),
        radius_mode=rm,
        origin_radius_l=rm.r_l if rm.kind == "finite_dag" else None,
        origin_radius_r=rm.r_r if rm.kind == "finite_dag" else None,
        window_width=win_w,
        barrier_symbols=find_barrier_symbols(dictionary),
        native_verified=native_ok,
        analysis=analysis,
    )


def find_cut_points(
    dictionary: BPEDictionary,
    text_or_syms: str | Sequence[int],
) -> list[int]:
    """Return all certified interior streaming cut offsets for `text_or_syms`."""
    syms = text_to_syms(text_or_syms) if isinstance(text_or_syms, str) else tuple(text_or_syms)
    return _find_cut_points_syms(dictionary, syms)


def safe_splice(
    dictionary: BPEDictionary,
    left_text: str,
    right_text: str,
    *,
    enforce_certified_cut: bool = True,
    use_native: bool = True,
) -> tuple[list[str], bool]:
    """Certify and splice two text chunks fail-closed (`TC3a`; blocks `BUG3` / `ATK-05`)."""
    lx = text_to_syms(left_text)
    ry = text_to_syms(right_text)
    py_cut = is_certified_cut(dictionary, lx, ry)
    cpp_cut = get_native_core().is_certified_cut(dictionary, lx, ry) if use_native else py_cut
    certified = py_cut and cpp_cut

    if not certified:
        if enforce_certified_cut:
            raise UncertifiedSpliceError(
                f"Refused uncertified BPE splice across boundary between {left_text[-8:]!r} and {right_text[:8]!r}"
            )
        return bpe_encode_text(dictionary, left_text + right_text), False

    enc_left = bpe_encode_text(dictionary, left_text)
    enc_right = bpe_encode_text(dictionary, right_text)
    joined = enc_left + enc_right
    # Defense-in-depth invariant check matching TC3a theorem
    full = bpe_encode_text(dictionary, left_text + right_text)
    if joined != full:
        raise UncertifiedSpliceError("Internal invariant mismatch on certified splice!")
    return joined, True


def verify_canonical_tiling(
    dictionary: BPEDictionary,
    text: str,
    claimed_tokens: Sequence[str],
    *,
    raise_on_error: bool = True,
) -> bool:
    """Verify `claimed_tokens` equals canonical priority-ordered BPE tiling (`ATK-06`)."""
    syms = text_to_syms(text)
    tiling = [text_to_syms(tok) for tok in claimed_tokens]
    ok = is_canonical_tiling(dictionary, syms, tiling)
    if not ok and raise_on_error:
        raise NonCanonicalTilingError(
            f"Claimed tokenization {list(claimed_tokens)!r} violates canonical BPE merge priority"
        )
    return ok


@dataclass(frozen=True)
class MaskCertResult:
    accepted: bool
    allowed_words: tuple[int, ...]
    allowed_popcount: int
    step_mass: RatPair | None
    native_avx512: bool
    reason: str


def certify_constrained_mask(
    grammar_words: Sequence[int],
    active_words: Sequence[int],
    *,
    ground_truth_in_c: bool = True,
    p_star: RatPair | None = None,
    weights: Sequence[int] | None = None,
    vocab_size: int | None = None,
    claimed_popcount: int | None = None,
    use_native: bool = True,
    raise_on_reject: bool = False,
) -> MaskCertResult:
    """Certify a 512-bit constrained-decoding token mask via AVX-512F + 2610.35328 gate."""
    p_star_val = p_star or RatPair(1, 4)
    if len(grammar_words) != len(active_words) or len(grammar_words) == 0:
        if raise_on_reject:
            raise ConstrainedMaskError("Mask word arrays must be non-empty and equal length")
        return MaskCertResult(False, (), 0, None, False, "invalid_mask_shape")

    if use_native:
        core = get_native_core()
        out_words, pop = core.filter_token_mask(grammar_words, active_words, use_avx512=True)
        avx = core.has_avx512f()
    else:
        out_words = [(int(g) & int(a)) & 0xFFFFFFFFFFFFFFFF for g, a in zip(grammar_words, active_words, strict=True)]
        pop = sum(w.bit_count() for w in out_words)
        avx = False

    if claimed_popcount is not None and claimed_popcount != pop:
        if raise_on_reject:
            raise ConstrainedMaskError(f"Forged popcount: claimed={claimed_popcount} actual={pop}")
        return MaskCertResult(False, tuple(out_words), pop, None, avx, "forged_mask_popcount_ATK12")

    if pop == 0:
        if raise_on_reject:
            raise ConstrainedMaskError("Dead-end constrained mask (0 allowed tokens, BUG4a/ATK-07)")
        return MaskCertResult(False, tuple(out_words), 0, RatPair(0, 1), avx, "dead_end_empty_mask_ATK07")

    if weights is not None:
        vsize = vocab_size if vocab_size is not None else len(weights)
        total_w = sum(int(w) for w in weights[:vsize])
        if use_native:
            allowed_w = get_native_core().masked_weight_sum_u64(out_words, weights, vsize)
        else:
            allowed_w = 0
            for idx in range(vsize):
                if (out_words[idx >> 6] >> (idx & 63)) & 1:
                    allowed_w += int(weights[idx])
        step_mass = RatPair(num=allowed_w, den=total_w)
    else:
        total_bits = len(grammar_words) * 64
        step_mass = RatPair(num=pop, den=total_bits)

    cd_cert = ConstrainedDecodingCert(
        ground_truth_in_c=ground_truth_in_c,
        p_star=p_star_val,
        step_masses=(step_mass,),
    )
    ok = check_non_degradation(cd_cert)
    if use_native:
        ok = ok and get_native_core().check_non_degradation(cd_cert)
    reason = "ok" if ok else ("excluded_ground_truth_ATK09" if not ground_truth_in_c else "non_degradation_failed")
    if not ok and raise_on_reject:
        raise ConstrainedMaskError(f"Constrained decoding mask rejected: {reason}")
    return MaskCertResult(
        accepted=ok,
        allowed_words=tuple(out_words),
        allowed_popcount=pop,
        step_mass=step_mass,
        native_avx512=avx,
        reason=reason,
    )


def count_symbolic_automaton(
    nfa: SymNFA,
    length: int,
    *,
    eps: Fraction = Fraction(1, 10),
    delta: float = 0.05,
    seed: int = 2026,
    raise_on_overlap: bool = False,
) -> SymCountReport:
    """Count accepted strings of length `L` over a disjoint-guard `SymNFA` (arXiv:2611.37245)."""
    rep = fpras_estimate_sym_nfa(nfa, length, eps=eps, delta=delta, seed=seed)
    if not rep.guards_disjoint and raise_on_overlap:
        raise OverlappingGuardError(rep.reason)
    return rep


def load_hf_tokenizer_merges(
    source: str | dict[str, Any] | Sequence[str] | Sequence[tuple[str, str]],
    *,
    max_rules: int | None = None,
    name: str = "hf_bpe",
) -> BPEDictionary:
    """Load BPE merge rules from HuggingFace `tokenizer.json` dict/JSON string or `merges.txt` lines."""
    raw_merges: list[tuple[str, str]] = []
    if isinstance(source, str):
        stripped = source.strip()
        if stripped.startswith("{"):
            parsed = json.loads(stripped)
            return load_hf_tokenizer_merges(parsed, max_rules=max_rules, name=name)
        lines = source.splitlines()
        return load_hf_tokenizer_merges(lines, max_rules=max_rules, name=name)
    if isinstance(source, dict):
        merges_field = source.get("model", {}).get("merges", source.get("merges", []))
        return load_hf_tokenizer_merges(merges_field, max_rules=max_rules, name=name)

    for item in source:
        if isinstance(item, str):
            line = item.strip()
            if not line or line.startswith("#version"):
                continue
            parts = line.split(" ")
            if len(parts) == 2:
                raw_merges.append((parts[0], parts[1]))
        elif isinstance(item, tuple | list) and len(item) == 2:
            raw_merges.append((str(item[0]), str(item[1])))
        if max_rules is not None and len(raw_merges) >= max_rules:
            break

    return BPEDictionary.from_str_merges(raw_merges, name=name)


def load_tiktoken_merges(
    merges: Sequence[tuple[bytes | str, bytes | str]],
    *,
    max_rules: int | None = None,
    name: str = "tiktoken_bpe",
) -> BPEDictionary:
    """Load ordered tiktoken-style byte/string merge pairs into a `BPEDictionary`."""
    rules: list[MergeRule] = []
    for u, v in merges:
        left = tuple(u) if isinstance(u, bytes) else text_to_syms(u)
        right = tuple(v) if isinstance(v, bytes) else text_to_syms(v)
        rules.append(MergeRule(left=left, right=right))
        if max_rules is not None and len(rules) >= max_rules:
            break
    return BPEDictionary(rules=tuple(rules), name=name)


def cl100k_selfpair_prefix_dict() -> BPEDictionary:
    """Realistic `cl100k_base` / `o200k_base` / `Llama-3` BPE prefix with merge #1 `(' ', ' ') -> '  '`."""
    merges = [
        (" ", " "),  # Merge #1: effective self-pair (BUG1 / TC1a -> R_L = infinity!)
        (" ", "t"),
        ("i", "n"),
        ("e", "r"),
        ("t", "h"),
        ("a", "n"),
        ("o", "n"),
        ("r", "e"),
        (" ", "a"),
        ("  ", "  "),  # Merge #10: higher-order self-pair ('  ', '  ') -> '    '
    ]
    return BPEDictionary.from_str_merges(merges, name="cl100k_o200k_llama3_prefix")


def gpt2_selfpair_prefix_dict() -> BPEDictionary:
    """Realistic `GPT-2` BPE prefix containing 41 common merges followed by merge #42 `(' ', ' ')`."""
    merges: list[tuple[str, str]] = [
        (" ", "t"),
        (" ", "a"),
        ("h", "e"),
        ("i", "n"),
        ("r", "e"),
        ("o", "n"),
        (" ", "th"),
        ("e", "r"),
        (" ", "s"),
        ("a", "t"),
        (" ", "w"),
        (" ", "o"),
        ("e", "n"),
        (" ", "c"),
        ("i", "t"),
        ("i", "s"),
        ("a", "n"),
        ("o", "r"),
        ("e", "s"),
        (" ", "b"),
        ("e", "d"),
        (" ", "f"),
        ("in", "g"),
        (" ", "p"),
        ("o", "u"),
        (" ", "an"),
        ("a", "l"),
        ("a", "r"),
        (" ", "to"),
        (" ", "m"),
        (" ", "of"),
        (" ", "in"),
        (" ", "d"),
        (" ", "h"),
        (" ", "and"),
        ("i", "c"),
        ("a", "s"),
        ("l", "e"),
        (" ", "th"),
        ("i", "o"),
        (" ", "l"),
        (" ", " "),  # Merge #42: effective self-pair (BUG1 / TC1a -> R_L = infinity!)
    ]
    return BPEDictionary.from_str_merges(merges, name="gpt2_merge42_selfpair_prefix")


def finite_dag_code_dict() -> BPEDictionary:
    """Self-pair-free finite-radius BPE dictionary representative of bounded JSON/code tokens."""
    merges = [
        ("t", "r"),
        ("u", "e"),
        ("tr", "ue"),
        ("f", "a"),
        ("l", "s"),
        ("fa", "ls"),
        ("fals", "e"),
        ("n", "u"),
        ("k", "v"),
    ]
    return BPEDictionary.from_str_merges(merges, name="finite_dag_json_code")
