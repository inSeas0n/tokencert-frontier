"""Tests for incremental DRed cache invalidation and C++20/AVX-512F native parity."""

from __future__ import annotations

import hashlib
import random

import pytest

from tokencert.checker import check_product_dag_rank
from tokencert.dred_cache import DRedCertificateCache, StaleCacheError
from tokencert.ir import ProductAutomaton, ProductEdge
from tokencert.native_bridge import get_native_core


def test_dred_cache_incremental_invalidation_and_tamper_rejection() -> None:
    state = {"v0": 10, "v1": 20, "v2": 30}
    cache = DRedCertificateCache()
    cache.register("e0", deps={0}, producer=lambda: state["v0"])
    cache.register("e1", deps={1}, producer=lambda: state["v1"])
    cache.register("e2", deps={2}, producer=lambda: state["v2"])

    # Delete phase only: accessing dirty e1 raises StaleCacheError; untouched e0 stays valid!
    cache.mark_dirty({1})
    with pytest.raises(StaleCacheError):
        cache.get_certified("e1")
    assert cache.get_certified("e0") == 10

    # Full apply_delta rederives ONLY e1 and leaves e0/e2 untouched
    state["v1"] = 99
    stats = cache.apply_delta({1})
    assert stats.recomputed_entries == 1
    assert stats.reused_entries == 2
    assert stats.stale_served == 0
    assert cache.get_certified("e1") == 99

    # Tampering internal value without updating digest must fail closed
    cache._entries["e0"].value = 999
    with pytest.raises(StaleCacheError):
        cache.get_certified("e0")


def test_native_avx512_vs_scalar_vs_python_tail_parity() -> None:
    core = get_native_core()
    assert core.abi_version() == 100

    # 1. Product-DAG non-multiple-of-16 tail check (19 edges = 16 + 3 tail)
    edges = tuple(ProductEdge(i, i + 1) for i in range(19))
    pa = ProductAutomaton(num_states=20, edges=edges)
    ranks = list(range(20))
    assert check_product_dag_rank(pa, ranks, 19) is True
    assert core.check_product_dag_ranks(pa, ranks, 19, use_avx512=True) == (True, -1)
    assert core.check_product_dag_ranks(pa, ranks, 19, use_avx512=False) == (True, -1)

    # Poison edge 18 (the very last masked tail lane!)
    bad_ranks = list(range(20))
    bad_ranks[19] = 18  # rank[18] == rank[19] -> violation at edge 18
    assert check_product_dag_rank(pa, bad_ranks, 19) is False
    assert core.check_product_dag_ranks(pa, bad_ranks, 19, use_avx512=True) == (False, 18)
    assert core.check_product_dag_ranks(pa, bad_ranks, 19, use_avx512=False) == (False, 18)

    # 2. 512-bit Token-Mask non-multiple-of-8 tail check (27 words = 24 + 3 tail)
    rng = random.Random(12345)
    g = [rng.getrandbits(64) for _ in range(27)]
    a = [rng.getrandbits(64) for _ in range(27)]
    exp_words = [x & y for x, y in zip(g, a, strict=True)]
    exp_pop = sum(w.bit_count() for w in exp_words)

    avx_words, avx_pop = core.filter_token_mask(g, a, use_avx512=True)
    sca_words, sca_pop = core.filter_token_mask(g, a, use_avx512=False)
    assert avx_words == exp_words and sca_words == exp_words
    assert avx_pop == exp_pop and sca_pop == exp_pop

    # Empty (dead-end) mask returns popcount == 0 without error
    zeros = [0] * 11
    z_words, z_pop = core.filter_token_mask(zeros, a[:11], use_avx512=True)
    assert z_words == zeros and z_pop == 0

    # 3. Masked exact u64 weight sum
    weights = [i + 1 for i in range(128)]
    mask_words = [0b10101, 0b11]  # bits 0, 2, 4, 64, 65
    expected_sum = weights[0] + weights[2] + weights[4] + weights[64] + weights[65]
    assert core.masked_weight_sum_u64(mask_words, weights, 128) == expected_sum

    # 4. SHA-256 bit-exact parity across boundary block lengths (0, 55, 56, 64, 128, 1000 bytes)
    for n in (0, 1, 55, 56, 63, 64, 65, 128, 1000):
        payload = bytes((i * 37 + 13) & 0xFF for i in range(n))
        assert core.sha256_hex(payload) == hashlib.sha256(payload).hexdigest()
