/*
 * TokenCert v1.0.0 — Zero-Dependency C++20 / AVX-512F Core Implementation.
 *
 * Compiled on Windows via VS 2022 BuildTools:
 *   cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /LD /W3 csrc\tokencert_core.cpp /Fe:artifacts\build\tokencert_core.dll
 *
 * Independent research by Jordan D. Endres (MIT License).
 */

#define TOKENCERT_BUILD_DLL 1
#include "tokencert_core.h"

#include <immintrin.h>
#if defined(_MSC_VER)
#include <intrin.h>
#pragma float_control(precise, on, push)
#pragma fp_contract(off)
#endif

#include <algorithm>
#include <cstring>
#include <vector>

namespace {

constexpr int32_t kAbiVersion = 100;

struct U128 {
    uint64_t hi;
    uint64_t lo;
};

inline U128 mul_u64_u128(uint64_t a, uint64_t b) noexcept {
#if defined(_MSC_VER) && defined(_M_X64)
    uint64_t hi = 0;
    uint64_t lo = _umul128(a, b, &hi);
    return U128{hi, lo};
#elif defined(__SIZEOF_INT128__)
    unsigned __int128 p = static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b);
    return U128{static_cast<uint64_t>(p >> 64), static_cast<uint64_t>(p)};
#else
    uint64_t a_lo = a & 0xFFFFFFFFULL;
    uint64_t a_hi = a >> 32;
    uint64_t b_lo = b & 0xFFFFFFFFULL;
    uint64_t b_hi = b >> 32;
    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;
    uint64_t carry = ((p0 >> 32) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL)) >> 32;
    uint64_t lo = p0 + (p1 << 32) + (p2 << 32);
    uint64_t hi = p3 + (p1 >> 32) + (p2 >> 32) + carry;
    return U128{hi, lo};
#endif
}

inline bool u128_le(U128 a, U128 b) noexcept {
    return (a.hi < b.hi) || (a.hi == b.hi && a.lo <= b.lo);
}

inline bool u128_eq(U128 a, U128 b) noexcept {
    return a.hi == b.hi && a.lo == b.lo;
}

inline U128 u128_add(U128 a, U128 b) noexcept {
    uint64_t lo = a.lo + b.lo;
    uint64_t carry = (lo < a.lo) ? 1ULL : 0ULL;
    return U128{a.hi + b.hi + carry, lo};
}

/* Exact 192-bit unsigned integer for overflow-free GAD 3-way product comparison. */
struct U192 {
    uint64_t w2;
    uint64_t w1;
    uint64_t w0;
};

inline U192 mul_u128_u64(U128 a, uint64_t b) noexcept {
    U128 p0 = mul_u64_u128(a.lo, b);
    U128 p1 = mul_u64_u128(a.hi, b);
    uint64_t w1 = p0.hi + p1.lo;
    uint64_t carry = (w1 < p0.hi) ? 1ULL : 0ULL;
    uint64_t w2 = p1.hi + carry;
    return U192{w2, w1, p0.lo};
}

inline bool u192_eq(U192 a, U192 b) noexcept {
    return a.w2 == b.w2 && a.w1 == b.w1 && a.w0 == b.w0;
}

struct TokSpan {
    uint32_t off;
    uint32_t len;
};

inline bool span_equals_rule_part(
    const uint32_t* seq_syms,
    TokSpan sp,
    const uint32_t* rule_syms,
    uint32_t r_off,
    uint32_t r_len
) noexcept {
    if (sp.len != r_len) {
        return false;
    }
    for (uint32_t k = 0; k < r_len; ++k) {
        if (seq_syms[sp.off + k] != rule_syms[r_off + k]) {
            return false;
        }
    }
    return true;
}

inline void apply_rule_in_place(
    std::vector<TokSpan>& cur,
    std::vector<TokSpan>& next,
    const uint32_t* seq_syms,
    const uint32_t* rule_syms,
    uint32_t l_off,
    uint32_t l_len,
    uint32_t r_off,
    uint32_t r_len
) {
    next.clear();
    const size_t n = cur.size();
    size_t i = 0;
    while (i < n) {
        if (i + 1 < n &&
            span_equals_rule_part(seq_syms, cur[i], rule_syms, l_off, l_len) &&
            span_equals_rule_part(seq_syms, cur[i + 1], rule_syms, r_off, r_len)) {
            next.push_back(TokSpan{cur[i].off, cur[i].len + cur[i + 1].len});
            i += 2;
        } else {
            next.push_back(cur[i]);
            i += 1;
        }
    }
    cur.swap(next);
}

inline uint32_t rotr32(uint32_t x, uint32_t n) noexcept {
    return (x >> n) | (x << (32U - n));
}

constexpr uint32_t kSha256K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U,
    0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
    0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU,
    0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
    0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U,
    0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U,
    0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

inline void sha256_compress(uint32_t state[8], const uint8_t block[64]) noexcept {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = (static_cast<uint32_t>(block[i * 4 + 0]) << 24) |
               (static_cast<uint32_t>(block[i * 4 + 1]) << 16) |
               (static_cast<uint32_t>(block[i * 4 + 2]) << 8) |
               (static_cast<uint32_t>(block[i * 4 + 3]));
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state[0];
    uint32_t b = state[1];
    uint32_t c = state[2];
    uint32_t d = state[3];
    uint32_t e = state[4];
    uint32_t f = state[5];
    uint32_t g = state[6];
    uint32_t h = state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + s1 + ch + kSha256K[i] + w[i];
        uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + maj;
        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }
    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
    state[4] += e;
    state[5] += f;
    state[6] += g;
    state[7] += h;
}

inline uint64_t popcnt64_portable(uint64_t x) noexcept {
#if defined(_MSC_VER) && defined(_M_X64)
    return __popcnt64(x);
#elif defined(__GNUC__) || defined(__clang__)
    return static_cast<uint64_t>(__builtin_popcountll(x));
#else
    uint64_t c = 0;
    while (x) {
        x &= (x - 1);
        ++c;
    }
    return c;
#endif
}

inline uint32_t ctz32_portable(uint32_t x) noexcept {
#if defined(_MSC_VER)
    unsigned long idx = 0;
    _BitScanForward(&idx, x);
    return static_cast<uint32_t>(idx);
#else
    return static_cast<uint32_t>(__builtin_ctz(x));
#endif
}

inline bool has_avx512_vpopcntdq() noexcept {
    static const bool kCached = []() noexcept -> bool {
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
        int info[4] = {0, 0, 0, 0};
        __cpuid(info, 0);
        if (info[0] < 7) {
            return false;
        }
        __cpuidex(info, 7, 0);
        return ((info[1] & (1 << 16)) != 0) && ((info[2] & (1 << 14)) != 0);
#elif defined(__AVX512VPOPCNTDQ__)
        return true;
#else
        return false;
#endif
    }();
    return kCached;
}

}  // namespace

extern "C" {

TOKENCERT_API int32_t tokencert_abi_version(void) {
    return kAbiVersion;
}

TOKENCERT_API int32_t tokencert_has_avx512f(void) {
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    int info[4] = {0, 0, 0, 0};
    __cpuid(info, 0);
    if (info[0] < 7) {
        return 0;
    }
    __cpuidex(info, 7, 0);
    return ((info[1] & (1 << 16)) != 0) ? 1 : 0;
#elif defined(__AVX512F__)
    return 1;
#else
    return 0;
#endif
}

TOKENCERT_API int32_t tokencert_check_product_dag_ranks_scalar(
    uint32_t num_states,
    const uint32_t* ranks,
    uint32_t num_edges,
    const uint32_t* edge_src,
    const uint32_t* edge_dst,
    uint32_t max_radius,
    int32_t* out_first_bad_edge
) {
    if (out_first_bad_edge != nullptr) {
        *out_first_bad_edge = -1;
    }
    if (num_edges == 0) {
        return 1;
    }
    if (ranks == nullptr || edge_src == nullptr || edge_dst == nullptr) {
        return -1;
    }
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (uint32_t i = 0; i < num_edges; ++i) {
        const uint32_t u = edge_src[i];
        const uint32_t v = edge_dst[i];
        if (u >= num_states || v >= num_states) {
            if (out_first_bad_edge != nullptr) {
                *out_first_bad_edge = static_cast<int32_t>(i);
            }
            return 0;
        }
        const uint32_t ru = ranks[u];
        const uint32_t rv = ranks[v];
        if (!(ru < rv && rv <= max_radius)) {
            if (out_first_bad_edge != nullptr) {
                *out_first_bad_edge = static_cast<int32_t>(i);
            }
            return 0;
        }
    }
    return 1;
}

TOKENCERT_API int32_t tokencert_check_product_dag_ranks_avx512(
    uint32_t num_states,
    const uint32_t* ranks,
    uint32_t num_edges,
    const uint32_t* edge_src,
    const uint32_t* edge_dst,
    uint32_t max_radius,
    int32_t* out_first_bad_edge
) {
    if (out_first_bad_edge != nullptr) {
        *out_first_bad_edge = -1;
    }
    if (num_edges == 0) {
        return 1;
    }
    if (ranks == nullptr || edge_src == nullptr || edge_dst == nullptr) {
        return -1;
    }
#if defined(__AVX512F__)
    /* Keep gather index strictly non-negative int32_t (num_states <= 2^31 - 1). */
    if (num_states > 0x7FFFFFFFU) {
        return tokencert_check_product_dag_ranks_scalar(
            num_states, ranks, num_edges, edge_src, edge_dst, max_radius, out_first_bad_edge);
    }
    const __m512i v_nstates = _mm512_set1_epi32(static_cast<int>(num_states));
    const __m512i v_radius = _mm512_set1_epi32(static_cast<int>(max_radius));
    const __m512i v_zero = _mm512_setzero_si512();

    uint32_t i = 0;
    for (; i + 16U <= num_edges; i += 16U) {
        const __m512i v_src = _mm512_loadu_si512(edge_src + i);
        const __m512i v_dst = _mm512_loadu_si512(edge_dst + i);

        const __mmask16 ok_src = _mm512_cmplt_epu32_mask(v_src, v_nstates);
        const __mmask16 ok_dst = _mm512_cmplt_epu32_mask(v_dst, v_nstates);
        const __mmask16 in_bounds = static_cast<__mmask16>(ok_src & ok_dst);
        if (in_bounds != static_cast<__mmask16>(0xFFFFU)) {
            const uint32_t bad_bits = static_cast<uint32_t>(0xFFFFU & (~in_bounds));
            if (out_first_bad_edge != nullptr) {
                *out_first_bad_edge = static_cast<int32_t>(i + ctz32_portable(bad_bits));
            }
            return 0;
        }

        const __m512i v_ru = _mm512_i32gather_epi32(v_src, ranks, 4);
        const __m512i v_rv = _mm512_i32gather_epi32(v_dst, ranks, 4);

        const __mmask16 ok_lt = _mm512_cmplt_epu32_mask(v_ru, v_rv);
        const __mmask16 ok_rad = _mm512_cmple_epu32_mask(v_rv, v_radius);
        const __mmask16 ok_all = static_cast<__mmask16>(ok_lt & ok_rad);
        if (ok_all != static_cast<__mmask16>(0xFFFFU)) {
            const uint32_t bad_bits = static_cast<uint32_t>(0xFFFFU & (~ok_all));
            if (out_first_bad_edge != nullptr) {
                *out_first_bad_edge = static_cast<int32_t>(i + ctz32_portable(bad_bits));
            }
            return 0;
        }
    }
    if (i < num_edges) {
        const uint32_t rem = num_edges - i;
        const __mmask16 lane_mask = static_cast<__mmask16>((1U << rem) - 1U);

        const __m512i v_src = _mm512_maskz_loadu_epi32(lane_mask, edge_src + i);
        const __m512i v_dst = _mm512_maskz_loadu_epi32(lane_mask, edge_dst + i);

        const __mmask16 ok_src = _mm512_mask_cmplt_epu32_mask(lane_mask, v_src, v_nstates);
        const __mmask16 ok_dst = _mm512_mask_cmplt_epu32_mask(lane_mask, v_dst, v_nstates);
        const __mmask16 in_bounds = static_cast<__mmask16>(ok_src & ok_dst);
        if (in_bounds != lane_mask) {
            const uint32_t bad_bits = static_cast<uint32_t>(lane_mask & (~in_bounds));
            if (out_first_bad_edge != nullptr) {
                *out_first_bad_edge = static_cast<int32_t>(i + ctz32_portable(bad_bits));
            }
            return 0;
        }

        const __m512i v_ru = _mm512_mask_i32gather_epi32(v_zero, lane_mask, v_src, ranks, 4);
        const __m512i v_rv = _mm512_mask_i32gather_epi32(v_zero, lane_mask, v_dst, ranks, 4);

        const __mmask16 ok_lt = _mm512_mask_cmplt_epu32_mask(lane_mask, v_ru, v_rv);
        const __mmask16 ok_rad = _mm512_mask_cmple_epu32_mask(lane_mask, v_rv, v_radius);
        const __mmask16 ok_all = static_cast<__mmask16>(ok_lt & ok_rad);
        if (ok_all != lane_mask) {
            const uint32_t bad_bits = static_cast<uint32_t>(lane_mask & (~ok_all));
            if (out_first_bad_edge != nullptr) {
                *out_first_bad_edge = static_cast<int32_t>(i + ctz32_portable(bad_bits));
            }
            return 0;
        }
    }
    return 1;
#else
    return tokencert_check_product_dag_ranks_scalar(
        num_states, ranks, num_edges, edge_src, edge_dst, max_radius, out_first_bad_edge);
#endif
}

TOKENCERT_API int32_t tokencert_check_cycle_witness(
    uint32_t num_states,
    uint32_t num_edges,
    const uint32_t* edge_src,
    const uint32_t* edge_dst,
    uint32_t num_cycle_states,
    const uint32_t* cycle_states
) {
    if (num_cycle_states < 2 || cycle_states == nullptr) {
        return 0;
    }
    if (cycle_states[0] != cycle_states[num_cycle_states - 1]) {
        return 0;
    }
    if (num_edges > 0 && (edge_src == nullptr || edge_dst == nullptr)) {
        return -1;
    }
    for (uint32_t i = 0; i < num_cycle_states; ++i) {
        if (cycle_states[i] >= num_states) {
            return 0;
        }
    }
    for (uint32_t i = 0; i + 1 < num_cycle_states; ++i) {
        const uint32_t u = cycle_states[i];
        const uint32_t v = cycle_states[i + 1];
        bool found = false;
        for (uint32_t e = 0; e < num_edges; ++e) {
            if (edge_src[e] == u && edge_dst[e] == v) {
                found = true;
                break;
            }
        }
        if (!found) {
            return 0;
        }
    }
    return 1;
}

TOKENCERT_API int32_t tokencert_check_cut_window(
    uint64_t r_l,
    uint64_t r_r,
    uint64_t win_a,
    uint64_t win_b
) {
    if (win_a > win_b) {
        return 0;
    }
    /* Overflow-safe check for r_l + r_r + 1 <= win_b - win_a */
    const uint64_t width = win_b - win_a;
    if (width == 0) {
        return 0;
    }
    const uint64_t need_minus_1 = width - 1ULL;
    if (r_l > need_minus_1) {
        return 0;
    }
    return (r_r <= (need_minus_1 - r_l)) ? 1 : 0;
}

TOKENCERT_API int32_t tokencert_filter_token_mask_scalar(
    uint32_t num_words,
    const uint64_t* grammar_mask,
    const uint64_t* active_mask,
    uint64_t* out_mask,
    uint64_t* out_popcount
) {
    if (out_popcount != nullptr) {
        *out_popcount = 0;
    }
    if (num_words == 0) {
        return 0;
    }
    if (grammar_mask == nullptr || active_mask == nullptr || out_mask == nullptr) {
        return -1;
    }
    uint64_t total = 0;
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (uint32_t i = 0; i < num_words; ++i) {
        const uint64_t w = grammar_mask[i] & active_mask[i];
        out_mask[i] = w;
        total += popcnt64_portable(w);
    }
    if (out_popcount != nullptr) {
        *out_popcount = total;
    }
    return (total > 0) ? 1 : 0;
}

TOKENCERT_API int32_t tokencert_filter_token_mask_avx512(
    uint32_t num_words,
    const uint64_t* grammar_mask,
    const uint64_t* active_mask,
    uint64_t* out_mask,
    uint64_t* out_popcount
) {
    if (out_popcount != nullptr) {
        *out_popcount = 0;
    }
    if (num_words == 0) {
        return 0;
    }
    if (grammar_mask == nullptr || active_mask == nullptr || out_mask == nullptr) {
        return -1;
    }
#if defined(__AVX512F__)
    uint64_t total = 0;
    uint32_t i = 0;
    if (has_avx512_vpopcntdq()) {
        __m512i v_acc0 = _mm512_setzero_si512();
        __m512i v_acc1 = _mm512_setzero_si512();
        for (; i + 16U <= num_words; i += 16U) {
            const __m512i vg0 = _mm512_loadu_si512(grammar_mask + i);
            const __m512i va0 = _mm512_loadu_si512(active_mask + i);
            const __m512i vr0 = _mm512_and_si512(vg0, va0);
            _mm512_storeu_si512(out_mask + i, vr0);
            v_acc0 = _mm512_add_epi64(v_acc0, _mm512_popcnt_epi64(vr0));

            const __m512i vg1 = _mm512_loadu_si512(grammar_mask + i + 8U);
            const __m512i va1 = _mm512_loadu_si512(active_mask + i + 8U);
            const __m512i vr1 = _mm512_and_si512(vg1, va1);
            _mm512_storeu_si512(out_mask + i + 8U, vr1);
            v_acc1 = _mm512_add_epi64(v_acc1, _mm512_popcnt_epi64(vr1));
        }
        for (; i + 8U <= num_words; i += 8U) {
            const __m512i vg = _mm512_loadu_si512(grammar_mask + i);
            const __m512i va = _mm512_loadu_si512(active_mask + i);
            const __m512i vr = _mm512_and_si512(vg, va);
            _mm512_storeu_si512(out_mask + i, vr);
            v_acc0 = _mm512_add_epi64(v_acc0, _mm512_popcnt_epi64(vr));
        }
        if (i < num_words) {
            const uint32_t rem = num_words - i;
            const __mmask8 mask = static_cast<__mmask8>((1U << rem) - 1U);
            const __m512i vg = _mm512_maskz_loadu_epi64(mask, grammar_mask + i);
            const __m512i va = _mm512_maskz_loadu_epi64(mask, active_mask + i);
            const __m512i vr = _mm512_and_si512(vg, va);
            _mm512_mask_storeu_epi64(out_mask + i, mask, vr);
            v_acc0 = _mm512_add_epi64(v_acc0, _mm512_popcnt_epi64(vr));
        }
        const __m512i v_sum = _mm512_add_epi64(v_acc0, v_acc1);
        total = static_cast<uint64_t>(_mm512_reduce_add_epi64(v_sum));
    } else {
        alignas(64) uint64_t lanes[8];
        while (i < num_words) {
            const uint32_t rem = num_words - i;
            const uint32_t cnt = (rem >= 8U) ? 8U : rem;
            const __mmask8 mask = (rem >= 8U)
                ? static_cast<__mmask8>(0xFFU)
                : static_cast<__mmask8>((1U << rem) - 1U);

            const __m512i vg = _mm512_maskz_loadu_epi64(mask, grammar_mask + i);
            const __m512i va = _mm512_maskz_loadu_epi64(mask, active_mask + i);
            const __m512i vres = _mm512_and_si512(vg, va);
            _mm512_mask_storeu_epi64(out_mask + i, mask, vres);
            _mm512_store_si512(lanes, vres);
            for (uint32_t k = 0; k < cnt; ++k) {
                total += popcnt64_portable(lanes[k]);
            }
            i += 8U;
        }
    }
    if (out_popcount != nullptr) {
        *out_popcount = total;
    }
    return (total > 0) ? 1 : 0;
#else
    return tokencert_filter_token_mask_scalar(
        num_words, grammar_mask, active_mask, out_mask, out_popcount);
#endif
}

TOKENCERT_API int32_t tokencert_masked_weight_sum_u64(
    uint32_t num_words,
    const uint64_t* allowed_mask,
    const uint64_t* weights,
    uint32_t vocab_size,
    uint64_t* out_sum
) {
    if (out_sum == nullptr) {
        return -1;
    }
    *out_sum = 0;
    if (num_words == 0 || vocab_size == 0) {
        return 0;
    }
    if (allowed_mask == nullptr || weights == nullptr) {
        return -1;
    }
    uint64_t acc = 0;
    for (uint32_t w_idx = 0; w_idx < num_words; ++w_idx) {
        uint64_t bits = allowed_mask[w_idx];
        const uint32_t base = w_idx * 64U;
        while (bits != 0) {
#if defined(_MSC_VER) && defined(_M_X64)
            unsigned long tz = 0;
            _BitScanForward64(&tz, bits);
            const uint32_t tok = base + static_cast<uint32_t>(tz);
#else
            const uint32_t tok = base + static_cast<uint32_t>(__builtin_ctzll(bits));
#endif
            if (tok < vocab_size) {
                acc += weights[tok];
            }
            bits &= (bits - 1ULL);
        }
    }
    *out_sum = acc;
    return (acc > 0) ? 1 : 0;
}

TOKENCERT_API int32_t tokencert_has_self_pair(
    uint32_t num_rules,
    const uint32_t* left_off,
    const uint32_t* left_len,
    const uint32_t* right_off,
    const uint32_t* right_len,
    const uint32_t* rule_syms
) {
    if (num_rules == 0) {
        return 0;
    }
    if (left_off == nullptr || left_len == nullptr ||
        right_off == nullptr || right_len == nullptr || rule_syms == nullptr) {
        return -1;
    }
    for (uint32_t r = 0; r < num_rules; ++r) {
        const uint32_t ll = left_len[r];
        const uint32_t rl = right_len[r];
        if (ll == 0 || ll != rl) {
            continue;
        }
        bool eq = true;
        for (uint32_t k = 0; k < ll; ++k) {
            if (rule_syms[left_off[r] + k] != rule_syms[right_off[r] + k]) {
                eq = false;
                break;
            }
        }
        if (eq) {
            return 1;
        }
    }
    return 0;
}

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
) {
    if (out_num_tokens == nullptr) {
        return -1;
    }
    *out_num_tokens = 0;
    if (input_len == 0) {
        return 1;
    }
    if (input_syms == nullptr || out_tok_lens == nullptr) {
        return -1;
    }
    if (num_rules > 0 &&
        (left_off == nullptr || left_len == nullptr ||
         right_off == nullptr || right_len == nullptr || rule_syms == nullptr)) {
        return -1;
    }

    std::vector<TokSpan> cur;
    std::vector<TokSpan> next;
    cur.reserve(input_len);
    next.reserve(input_len);
    for (uint32_t i = 0; i < input_len; ++i) {
        cur.push_back(TokSpan{i, 1});
    }
    for (uint32_t r = 0; r < num_rules; ++r) {
        apply_rule_in_place(
            cur, next, input_syms, rule_syms,
            left_off[r], left_len[r], right_off[r], right_len[r]);
    }
    if (cur.size() > out_cap) {
        *out_num_tokens = static_cast<uint32_t>(cur.size());
        return -2;
    }
    for (size_t i = 0; i < cur.size(); ++i) {
        out_tok_lens[i] = cur[i].len;
    }
    *out_num_tokens = static_cast<uint32_t>(cur.size());
    return 1;
}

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
) {
    if (left_input_len == 0 || right_input_len == 0 || num_rules == 0) {
        return 1;
    }
    if (left_input_syms == nullptr || right_input_syms == nullptr ||
        left_off == nullptr || left_len == nullptr ||
        right_off == nullptr || right_len == nullptr || rule_syms == nullptr) {
        return -1;
    }

    std::vector<TokSpan> xs;
    std::vector<TokSpan> ys;
    std::vector<TokSpan> tmp;
    xs.reserve(left_input_len);
    ys.reserve(right_input_len);
    tmp.reserve(std::max(left_input_len, right_input_len));

    for (uint32_t i = 0; i < left_input_len; ++i) {
        xs.push_back(TokSpan{i, 1});
    }
    for (uint32_t i = 0; i < right_input_len; ++i) {
        ys.push_back(TokSpan{i, 1});
    }

    for (uint32_t r = 0; r < num_rules; ++r) {
        if (!xs.empty() && !ys.empty()) {
            const TokSpan lx = xs.back();
            const TokSpan hy = ys.front();
            if (span_equals_rule_part(left_input_syms, lx, rule_syms, left_off[r], left_len[r]) &&
                span_equals_rule_part(right_input_syms, hy, rule_syms, right_off[r], right_len[r])) {
                return 0;
            }
        }
        apply_rule_in_place(
            xs, tmp, left_input_syms, rule_syms,
            left_off[r], left_len[r], right_off[r], right_len[r]);
        apply_rule_in_place(
            ys, tmp, right_input_syms, rule_syms,
            left_off[r], left_len[r], right_off[r], right_len[r]);
    }
    return 1;
}

TOKENCERT_API int32_t tokencert_check_non_degradation(
    int32_t ground_truth_in_c,
    uint64_t p_star_num,
    uint64_t p_star_den,
    uint32_t num_steps,
    const uint64_t* step_num,
    const uint64_t* step_den
) {
    if (ground_truth_in_c == 0) {
        return 0;
    }
    if (p_star_num == 0 || p_star_num > p_star_den) {
        return 0;
    }
    if (num_steps > 0 && (step_num == nullptr || step_den == nullptr)) {
        return -1;
    }
    for (uint32_t i = 0; i < num_steps; ++i) {
        if (step_num[i] == 0 || step_num[i] > step_den[i]) {
            return 0;
        }
    }
    return 1;
}

TOKENCERT_API int32_t tokencert_check_gad_cert(
    uint64_t branch_a_num,
    uint64_t branch_a_den,
    uint64_t branch_b_num,
    uint64_t branch_b_den,
    uint64_t claimed_a_num,
    uint64_t claimed_a_den
) {
    if (branch_a_num == 0 || branch_a_den == 0 ||
        branch_b_num == 0 || branch_b_den == 0 ||
        claimed_a_num == 0 || claimed_a_den == 0) {
        return 0;
    }
    /*
     * gadExactBranchA = a / (a + b)
     *   = (a_num * b_den) / (a_num * b_den + b_num * a_den)
     * Verify claimed_a_num * (a_num * b_den + b_num * a_den) == (a_num * b_den) * claimed_a_den
     * using exact 192-bit overflow-free arithmetic.
     */
    const U128 term_a = mul_u64_u128(branch_a_num, branch_b_den);
    const U128 term_b = mul_u64_u128(branch_b_num, branch_a_den);
    const U128 sum_ab = u128_add(term_a, term_b);
    const U192 lhs = mul_u128_u64(sum_ab, claimed_a_num);
    const U192 rhs = mul_u128_u64(term_a, claimed_a_den);
    return u192_eq(lhs, rhs) ? 1 : 0;
}

TOKENCERT_API int32_t tokencert_check_sym_guards(
    uint32_t num_guards,
    const uint64_t* guard_lo,
    const uint64_t* guard_hi,
    uint64_t claimed_total,
    uint64_t fpras_est,
    uint64_t eps_num,
    uint64_t eps_den
) {
    if (num_guards > 0 && (guard_lo == nullptr || guard_hi == nullptr)) {
        return -1;
    }
    uint64_t total = 0;
    for (uint32_t i = 0; i < num_guards; ++i) {
        if (guard_lo[i] > guard_hi[i]) {
            return 0;
        }
        const uint64_t card = (guard_hi[i] - guard_lo[i]) + 1ULL;
        total += card;
        for (uint32_t j = i + 1; j < num_guards; ++j) {
            if (!(guard_hi[i] < guard_lo[j] || guard_hi[j] < guard_lo[i])) {
                return 0;
            }
        }
    }
    if (claimed_total != total) {
        return 0;
    }
    if (eps_num == 0 || eps_num >= eps_den) {
        return 0;
    }
    const U128 lo_bound = mul_u64_u128(eps_den - eps_num, claimed_total);
    const U128 mid_val = mul_u64_u128(eps_den, fpras_est);
    const U128 hi_bound = mul_u64_u128(eps_den + eps_num, claimed_total);
    return (u128_le(lo_bound, mid_val) && u128_le(mid_val, hi_bound)) ? 1 : 0;
}

TOKENCERT_API int32_t tokencert_check_dred_reuse(
    uint64_t entry_epoch,
    uint64_t live_epoch,
    uint32_t num_deps,
    const uint32_t* deps,
    uint32_t num_dirty,
    const uint32_t* dirty
) {
    if (entry_epoch == live_epoch) {
        return 1;
    }
    if (num_deps == 0 || num_dirty == 0) {
        return 1;
    }
    if (deps == nullptr || dirty == nullptr) {
        return -1;
    }
    for (uint32_t i = 0; i < num_deps; ++i) {
        const uint32_t d = deps[i];
        for (uint32_t j = 0; j < num_dirty; ++j) {
            if (d == dirty[j]) {
                return 0;
            }
        }
    }
    return 1;
}

TOKENCERT_API int32_t tokencert_sha256(
    const uint8_t* data,
    uint64_t len,
    uint8_t out_digest32[32],
    char out_hex65[65]
) {
    if (len > 0 && data == nullptr) {
        return -1;
    }
    uint32_t state[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };
    uint64_t offset = 0;
    while (offset + 64ULL <= len) {
        sha256_compress(state, data + offset);
        offset += 64ULL;
    }
    uint8_t tail[128];
    std::memset(tail, 0, sizeof(tail));
    const uint64_t rem = len - offset;
    if (rem > 0) {
        std::memcpy(tail, data + offset, static_cast<size_t>(rem));
    }
    tail[rem] = 0x80U;
    const size_t total_tail = (rem < 56ULL) ? 64U : 128U;
    const uint64_t bit_len = len * 8ULL;
    for (int i = 0; i < 8; ++i) {
        tail[total_tail - 8U + i] = static_cast<uint8_t>((bit_len >> ((7 - i) * 8)) & 0xFFULL);
    }
    sha256_compress(state, tail);
    if (total_tail == 128U) {
        sha256_compress(state, tail + 64);
    }

    static constexpr char kHex[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        const uint8_t b0 = static_cast<uint8_t>((state[i] >> 24) & 0xFFU);
        const uint8_t b1 = static_cast<uint8_t>((state[i] >> 16) & 0xFFU);
        const uint8_t b2 = static_cast<uint8_t>((state[i] >> 8) & 0xFFU);
        const uint8_t b3 = static_cast<uint8_t>(state[i] & 0xFFU);
        if (out_digest32 != nullptr) {
            out_digest32[i * 4 + 0] = b0;
            out_digest32[i * 4 + 1] = b1;
            out_digest32[i * 4 + 2] = b2;
            out_digest32[i * 4 + 3] = b3;
        }
        if (out_hex65 != nullptr) {
            out_hex65[i * 8 + 0] = kHex[b0 >> 4];
            out_hex65[i * 8 + 1] = kHex[b0 & 0xFU];
            out_hex65[i * 8 + 2] = kHex[b1 >> 4];
            out_hex65[i * 8 + 3] = kHex[b1 & 0xFU];
            out_hex65[i * 8 + 4] = kHex[b2 >> 4];
            out_hex65[i * 8 + 5] = kHex[b2 & 0xFU];
            out_hex65[i * 8 + 6] = kHex[b3 >> 4];
            out_hex65[i * 8 + 7] = kHex[b3 & 0xFU];
        }
    }
    if (out_hex65 != nullptr) {
        out_hex65[64] = '\0';
    }
    return 1;
}

}  // extern "C"

#if defined(_MSC_VER)
#pragma float_control(pop)
#endif
