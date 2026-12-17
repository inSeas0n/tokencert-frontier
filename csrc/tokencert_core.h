#pragma once
/*
 * TokenCert v1.0.0 — Frozen Zero-Dependency C++20 / AVX-512F C-ABI Header.
 *
 * Mirror of the Pure-Init Lean 4.37.0 certificate checker (`TokenCert.*`),
 * providing:
 *   - AVX-512F batch product-DAG topological edge-rank verification (masked tails)
 *   - AVX-512F 512-bit constrained-decoding token-mask filtering & popcount
 *   - Canonical stagewise BPE encoder, self-pair detector & cut-boundary scanner
 *   - Overflow-safe exact rational TC4a (2610.35328) & TC4b GAD (2405.21047) checkers
 *   - Disjoint-guard symbolic-NFA exact count & FPRAS envelope checker (2611.37245)
 *   - Incremental DRed cache freshness checker & FIPS 180-4 SHA-256
 *
 * Independent research by Jordan D. Endres (MIT License).
 */

#include <stdint.h>

#if defined(_MSC_VER)
#pragma float_control(precise, on, push)
#pragma fp_contract(off)
#if defined(TOKENCERT_BUILD_DLL)
#define TOKENCERT_API __declspec(dllexport)
#else
#define TOKENCERT_API __declspec(dllimport)
#endif
#else
#define TOKENCERT_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ABI & ISA capabilities */
TOKENCERT_API int32_t tokencert_abi_version(void);
TOKENCERT_API int32_t tokencert_has_avx512f(void);

/* Product-Automaton DAG strict topological edge-rank checker (TC2a / ATK-02 / ATK-03) */
TOKENCERT_API int32_t tokencert_check_product_dag_ranks_avx512(
    uint32_t num_states,
    const uint32_t* ranks,
    uint32_t num_edges,
    const uint32_t* edge_src,
    const uint32_t* edge_dst,
    uint32_t max_radius,
    int32_t* out_first_bad_edge
);

TOKENCERT_API int32_t tokencert_check_product_dag_ranks_scalar(
    uint32_t num_states,
    const uint32_t* ranks,
    uint32_t num_edges,
    const uint32_t* edge_src,
    const uint32_t* edge_dst,
    uint32_t max_radius,
    int32_t* out_first_bad_edge
);

/* Product-Automaton cycle witness verification (BUG2) */
TOKENCERT_API int32_t tokencert_check_cycle_witness(
    uint32_t num_states,
    uint32_t num_edges,
    const uint32_t* edge_src,
    const uint32_t* edge_dst,
    uint32_t num_cycle_states,
    const uint32_t* cycle_states
);

/* Dense streaming cut window check W = R_L + R_R + 1 (TC2b / ATK-04) */
TOKENCERT_API int32_t tokencert_check_cut_window(
    uint64_t r_l,
    uint64_t r_r,
    uint64_t win_a,
    uint64_t win_b
);

/* 512-bit constrained-decoding token-mask filtering & popcount (TC4a / BUG4a) */
TOKENCERT_API int32_t tokencert_filter_token_mask_avx512(
    uint32_t num_words,
    const uint64_t* grammar_mask,
    const uint64_t* active_mask,
    uint64_t* out_mask,
    uint64_t* out_popcount
);

TOKENCERT_API int32_t tokencert_filter_token_mask_scalar(
    uint32_t num_words,
    const uint64_t* grammar_mask,
    const uint64_t* active_mask,
    uint64_t* out_mask,
    uint64_t* out_popcount
);

/* Exact integer weight sum over allowed bits of a 512-bit token mask (zero float drift) */
TOKENCERT_API int32_t tokencert_masked_weight_sum_u64(
    uint32_t num_words,
    const uint64_t* allowed_mask,
    const uint64_t* weights,
    uint32_t vocab_size,
    uint64_t* out_sum
);

/*
 * Flattened BPE dictionary representation:
 *   num_rules rules; rule i has:
 *     left  = rule_syms[left_off[i]  .. left_off[i]  + left_len[i])
 *     right = rule_syms[right_off[i] .. right_off[i] + right_len[i])
 */
TOKENCERT_API int32_t tokencert_has_self_pair(
    uint32_t num_rules,
    const uint32_t* left_off,
    const uint32_t* left_len,
    const uint32_t* right_off,
    const uint32_t* right_len,
    const uint32_t* rule_syms
);

/* Canonical stagewise BPE encoder (TC1 / TC3): writes token symbol lengths into out_tok_lens */
TOKENCERT_API int32_t tokencert_bpe_encode_lens(
    uint32_t num_rules,
    const uint32_t* left_off,
    const uint32_t* left_len,
    const uint32_t* right_off,
    const uint32_t* right_len,
    const uint32_t* rule_syms,
    uint32_t input_len,
    const uint32_t* input_syms,
    uint32_t out_cap,
    uint32_t* out_tok_lens,
    uint32_t* out_num_tokens
);

/* Certified stagewise cut-boundary scanner (TC3a / BUG3) */
TOKENCERT_API int32_t tokencert_is_certified_cut(
    uint32_t num_rules,
    const uint32_t* left_off,
    const uint32_t* left_len,
    const uint32_t* right_off,
    const uint32_t* right_len,
    const uint32_t* rule_syms,
    uint32_t left_input_len,
    const uint32_t* left_input_syms,
    uint32_t right_input_len,
    const uint32_t* right_input_syms
);

/* Exact rational TC4a (arXiv:2610.35328) non-degradation checker */
TOKENCERT_API int32_t tokencert_check_non_degradation(
    int32_t ground_truth_in_c,
    uint64_t p_star_num,
    uint64_t p_star_den,
    uint32_t num_steps,
    const uint64_t* step_num,
    const uint64_t* step_den
);

/* Exact rational TC4b (arXiv:2405.21047) GAD conditional odds alignment checker */
TOKENCERT_API int32_t tokencert_check_gad_cert(
    uint64_t branch_a_num,
    uint64_t branch_a_den,
    uint64_t branch_b_num,
    uint64_t branch_b_den,
    uint64_t claimed_a_num,
    uint64_t claimed_a_den
);

/* Exact TC5 (arXiv:2611.37245) disjoint-guard symbolic-NFA count & FPRAS envelope checker */
TOKENCERT_API int32_t tokencert_check_sym_guards(
    uint32_t num_guards,
    const uint64_t* guard_lo,
    const uint64_t* guard_hi,
    uint64_t claimed_total,
    uint64_t fpras_est,
    uint64_t eps_num,
    uint64_t eps_den
);

/* Incremental DRed cache reuse checker */
TOKENCERT_API int32_t tokencert_check_dred_reuse(
    uint64_t entry_epoch,
    uint64_t live_epoch,
    uint32_t num_deps,
    const uint32_t* deps,
    uint32_t num_dirty,
    const uint32_t* dirty
);

/* Canonical FIPS 180-4 SHA-256 hashing */
TOKENCERT_API int32_t tokencert_sha256(
    const uint8_t* data,
    uint64_t len,
    uint8_t out_digest32[32],
    char out_hex65[65]
);

#ifdef __cplusplus
}
#endif

#if defined(_MSC_VER)
#pragma float_control(pop)
#endif
