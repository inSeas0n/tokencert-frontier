"""TokenCert v1.0.0 — Proof-Carrying BPE Radius, Cut-Splicing & GAD Certifier."""

from __future__ import annotations

from tokencert.bpe_engine import (
    ProductAnalysis,
    bpe_encode_syms,
    bpe_encode_text,
    build_disjoint_product_automaton,
    has_self_pair_rule,
    is_certified_cut,
)
from tokencert.checker import (
    CertCheckReport,
    check_token_cert,
    check_token_cert_detailed,
)
from tokencert.dred_cache import DRedCertificateCache, StaleCacheError
from tokencert.gad_verifier import (
    GrammarTreeNode,
    audit_grammar_tree,
    build_bug4b_tree,
    build_deadend_bug4a_tree,
    verify_non_degradation_detailed,
    verify_two_branch_gad,
)
from tokencert.ir import (
    BPEDictionary,
    ConstrainedDecodingCert,
    CutPlan,
    DRedMeta,
    GADCert,
    GuardInterval,
    MergeRule,
    ProductAutomaton,
    ProductEdge,
    RadiusCertMode,
    RatPair,
    SchemaValidationError,
    SymGuardCert,
    SymNFA,
    SymTransition,
    TokenCert,
)
from tokencert.native_bridge import NativeTokenCertCore, get_native_core
from tokencert.shim import (
    ConstrainedMaskError,
    DictionaryCertResult,
    MaskCertResult,
    NonCanonicalTilingError,
    UncertifiedSpliceError,
    certify_constrained_mask,
    certify_dictionary,
    cl100k_selfpair_prefix_dict,
    count_symbolic_automaton,
    find_cut_points,
    finite_dag_code_dict,
    gpt2_selfpair_prefix_dict,
    load_hf_tokenizer_merges,
    load_tiktoken_merges,
    safe_splice,
    verify_canonical_tiling,
)
from tokencert.symbolic_count import (
    OverlappingGuardError,
    SymCountReport,
    exact_sym_nfa_count,
    fpras_estimate_sym_nfa,
)
from tokencert.synthesizer import (
    synthesize_cut_plan,
    synthesize_full_cert,
    synthesize_gad_cert,
    synthesize_radius_certificate,
)
from tokencert.verify import FourWayParityReport, verify_golden_vectors_four_way

__version__ = "1.0.0"

__all__ = [
    "BPEDictionary",
    "CertCheckReport",
    "ConstrainedDecodingCert",
    "ConstrainedMaskError",
    "CutPlan",
    "DRedCertificateCache",
    "DRedMeta",
    "DictionaryCertResult",
    "FourWayParityReport",
    "GADCert",
    "GrammarTreeNode",
    "GuardInterval",
    "MaskCertResult",
    "MergeRule",
    "NativeTokenCertCore",
    "NonCanonicalTilingError",
    "OverlappingGuardError",
    "ProductAnalysis",
    "ProductAutomaton",
    "ProductEdge",
    "RadiusCertMode",
    "RatPair",
    "SchemaValidationError",
    "StaleCacheError",
    "SymCountReport",
    "SymGuardCert",
    "SymNFA",
    "SymTransition",
    "TokenCert",
    "UncertifiedSpliceError",
    "__version__",
    "audit_grammar_tree",
    "bpe_encode_syms",
    "bpe_encode_text",
    "build_bug4b_tree",
    "build_deadend_bug4a_tree",
    "build_disjoint_product_automaton",
    "certify_constrained_mask",
    "certify_dictionary",
    "check_token_cert",
    "check_token_cert_detailed",
    "cl100k_selfpair_prefix_dict",
    "count_symbolic_automaton",
    "dispatch_mcp_request",
    "exact_sym_nfa_count",
    "find_cut_points",
    "finite_dag_code_dict",
    "fpras_estimate_sym_nfa",
    "get_native_core",
    "gpt2_selfpair_prefix_dict",
    "has_self_pair_rule",
    "is_certified_cut",
    "load_hf_tokenizer_merges",
    "load_tiktoken_merges",
    "safe_splice",
    "synthesize_cut_plan",
    "synthesize_full_cert",
    "synthesize_gad_cert",
    "synthesize_radius_certificate",
    "verify_canonical_tiling",
    "verify_golden_vectors_four_way",
    "verify_non_degradation_detailed",
    "verify_two_branch_gad",
]


def __getattr__(name: str) -> object:
    if name == "dispatch_mcp_request":
        from tokencert.mcp_adapter import dispatch_mcp_request

        return dispatch_mcp_request
    raise AttributeError(f"module 'tokencert' has no attribute {name!r}")
