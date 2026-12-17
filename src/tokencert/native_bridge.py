"""Strictly typed ctypes bridge to the zero-dependency C++20 / AVX-512F core DLL.

Loads `artifacts/build/tokencert_core.dll` dynamically relative to the repository root
(or via `TOKENCERT_DLL_PATH`) with explicit `argtypes` / `restype` on every exported
symbol from `csrc/tokencert_core.h`.
"""

from __future__ import annotations

import ctypes
import os
from collections.abc import Sequence
from pathlib import Path
from typing import Any

from tokencert.ir import (
    BPEDictionary,
    ConstrainedDecodingCert,
    DRedMeta,
    GADCert,
    ProductAutomaton,
    SymGuardCert,
    TokenCert,
    canonical_json_bytes,
)


class NativeLibraryError(RuntimeError):
    """Raised when `tokencert_core.dll` cannot be found or has an incompatible ABI."""


def default_dll_path() -> Path:
    """Resolve `artifacts/build/tokencert_core.dll` relative to package location."""
    env_override = os.environ.get("TOKENCERT_DLL_PATH")
    if env_override:
        return Path(env_override)
    repo_root = Path(__file__).resolve().parents[2]
    return repo_root / "artifacts" / "build" / "tokencert_core.dll"


def _pack_dictionary(
    dictionary: BPEDictionary,
) -> tuple[int, Any, Any, Any, Any, Any]:
    """Pack a `BPEDictionary` into flat `uint32` ctypes buffers matching `tokencert_core.h`."""
    num_rules = len(dictionary.rules)
    left_off = (ctypes.c_uint32 * max(1, num_rules))()
    left_len = (ctypes.c_uint32 * max(1, num_rules))()
    right_off = (ctypes.c_uint32 * max(1, num_rules))()
    right_len = (ctypes.c_uint32 * max(1, num_rules))()
    syms_list: list[int] = []
    for i, r in enumerate(dictionary.rules):
        left_off[i] = len(syms_list)
        left_len[i] = len(r.left)
        syms_list.extend(r.left)
        right_off[i] = len(syms_list)
        right_len[i] = len(r.right)
        syms_list.extend(r.right)
    syms_arr = (ctypes.c_uint32 * max(1, len(syms_list)))(*syms_list)
    return num_rules, left_off, left_len, right_off, right_len, syms_arr


class NativeTokenCertCore:
    """Typed Python wrapper for `tokencert_core.dll` (C++20 / AVX-512F)."""

    def __init__(self, dll_path: Path | None = None) -> None:
        path = dll_path or default_dll_path()
        if not path.is_file():
            raise NativeLibraryError(f"Native DLL not found at {path}")
        self.dll_path = path
        lib = ctypes.CDLL(str(path))
        self._lib = lib
        self._bind_signatures()
        abi = self.abi_version()
        if abi != 100:
            raise NativeLibraryError(f"Unexpected tokencert_core ABI version: {abi} (expected 100)")

    def _bind_signatures(self) -> None:
        u32_p = ctypes.POINTER(ctypes.c_uint32)
        i32_p = ctypes.POINTER(ctypes.c_int32)
        u64_p = ctypes.POINTER(ctypes.c_uint64)
        u8_p = ctypes.POINTER(ctypes.c_uint8)
        c_p = ctypes.c_char_p

        lib = self._lib
        lib.tokencert_abi_version.argtypes = []
        lib.tokencert_abi_version.restype = ctypes.c_int32

        lib.tokencert_has_avx512f.argtypes = []
        lib.tokencert_has_avx512f.restype = ctypes.c_int32

        dag_args = [
            ctypes.c_uint32,
            u32_p,
            ctypes.c_uint32,
            u32_p,
            u32_p,
            ctypes.c_uint32,
            i32_p,
        ]
        lib.tokencert_check_product_dag_ranks_avx512.argtypes = dag_args
        lib.tokencert_check_product_dag_ranks_avx512.restype = ctypes.c_int32
        lib.tokencert_check_product_dag_ranks_scalar.argtypes = dag_args
        lib.tokencert_check_product_dag_ranks_scalar.restype = ctypes.c_int32

        lib.tokencert_check_cycle_witness.argtypes = [
            ctypes.c_uint32,
            ctypes.c_uint32,
            u32_p,
            u32_p,
            ctypes.c_uint32,
            u32_p,
        ]
        lib.tokencert_check_cycle_witness.restype = ctypes.c_int32

        lib.tokencert_check_cut_window.argtypes = [
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
        ]
        lib.tokencert_check_cut_window.restype = ctypes.c_int32

        mask_args = [ctypes.c_uint32, u64_p, u64_p, u64_p, u64_p]
        lib.tokencert_filter_token_mask_avx512.argtypes = mask_args
        lib.tokencert_filter_token_mask_avx512.restype = ctypes.c_int32
        lib.tokencert_filter_token_mask_scalar.argtypes = mask_args
        lib.tokencert_filter_token_mask_scalar.restype = ctypes.c_int32

        lib.tokencert_masked_weight_sum_u64.argtypes = [
            ctypes.c_uint32,
            u64_p,
            u64_p,
            ctypes.c_uint32,
            u64_p,
        ]
        lib.tokencert_masked_weight_sum_u64.restype = ctypes.c_int32

        lib.tokencert_has_self_pair.argtypes = [
            ctypes.c_uint32,
            u32_p,
            u32_p,
            u32_p,
            u32_p,
            u32_p,
        ]
        lib.tokencert_has_self_pair.restype = ctypes.c_int32

        lib.tokencert_bpe_encode_lens.argtypes = [
            ctypes.c_uint32,
            u32_p,
            u32_p,
            u32_p,
            u32_p,
            u32_p,
            ctypes.c_uint32,
            u32_p,
            ctypes.c_uint32,
            u32_p,
            u32_p,
        ]
        lib.tokencert_bpe_encode_lens.restype = ctypes.c_int32

        lib.tokencert_is_certified_cut.argtypes = [
            ctypes.c_uint32,
            u32_p,
            u32_p,
            u32_p,
            u32_p,
            u32_p,
            ctypes.c_uint32,
            u32_p,
            ctypes.c_uint32,
            u32_p,
        ]
        lib.tokencert_is_certified_cut.restype = ctypes.c_int32

        lib.tokencert_check_non_degradation.argtypes = [
            ctypes.c_int32,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint32,
            u64_p,
            u64_p,
        ]
        lib.tokencert_check_non_degradation.restype = ctypes.c_int32

        lib.tokencert_check_gad_cert.argtypes = [ctypes.c_uint64] * 6
        lib.tokencert_check_gad_cert.restype = ctypes.c_int32

        lib.tokencert_check_sym_guards.argtypes = [
            ctypes.c_uint32,
            u64_p,
            u64_p,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint64,
        ]
        lib.tokencert_check_sym_guards.restype = ctypes.c_int32

        lib.tokencert_check_dred_reuse.argtypes = [
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint32,
            u32_p,
            ctypes.c_uint32,
            u32_p,
        ]
        lib.tokencert_check_dred_reuse.restype = ctypes.c_int32

        lib.tokencert_sha256.argtypes = [u8_p, ctypes.c_uint64, u8_p, c_p]
        lib.tokencert_sha256.restype = ctypes.c_int32

    def abi_version(self) -> int:
        return int(self._lib.tokencert_abi_version())

    def has_avx512f(self) -> bool:
        return bool(self._lib.tokencert_has_avx512f())

    def check_product_dag_ranks_buffers(
        self,
        num_states: int,
        ranks_arr: Any,
        num_edges: int,
        src_arr: Any,
        dst_arr: Any,
        max_radius: int,
        *,
        use_avx512: bool = True,
    ) -> tuple[bool, int]:
        """Zero-copy ctypes array entrypoint for high-throughput AVX-512 vs scalar benchmarks."""
        bad_edge = ctypes.c_int32(-1)
        fn = (
            self._lib.tokencert_check_product_dag_ranks_avx512
            if use_avx512
            else self._lib.tokencert_check_product_dag_ranks_scalar
        )
        rc = int(
            fn(
                num_states,
                ranks_arr,
                num_edges,
                src_arr,
                dst_arr,
                max_radius,
                ctypes.byref(bad_edge),
            )
        )
        return rc == 1, int(bad_edge.value)

    def check_product_dag_ranks(
        self,
        pa: ProductAutomaton,
        ranks: Sequence[int],
        max_radius: int,
        *,
        use_avx512: bool = True,
    ) -> tuple[bool, int]:
        if len(ranks) != pa.num_states:
            return False, -2
        n_states = pa.num_states
        n_edges = len(pa.edges)
        ranks_arr = (ctypes.c_uint32 * max(1, n_states))(*ranks)
        src_arr = (ctypes.c_uint32 * max(1, n_edges))(*(e.src for e in pa.edges))
        dst_arr = (ctypes.c_uint32 * max(1, n_edges))(*(e.dst for e in pa.edges))
        return self.check_product_dag_ranks_buffers(
            n_states,
            ranks_arr,
            n_edges,
            src_arr,
            dst_arr,
            max_radius,
            use_avx512=use_avx512,
        )

    def check_cycle_witness(self, pa: ProductAutomaton, cycle_states: Sequence[int]) -> bool:
        n_edges = len(pa.edges)
        n_cyc = len(cycle_states)
        src_arr = (ctypes.c_uint32 * max(1, n_edges))(*(e.src for e in pa.edges))
        dst_arr = (ctypes.c_uint32 * max(1, n_edges))(*(e.dst for e in pa.edges))
        cyc_arr = (ctypes.c_uint32 * max(1, n_cyc))(*cycle_states)
        rc = int(
            self._lib.tokencert_check_cycle_witness(
                pa.num_states, n_edges, src_arr, dst_arr, n_cyc, cyc_arr
            )
        )
        return rc == 1

    def check_cut_window(self, r_l: int, r_r: int, window_a: int, window_b: int) -> bool:
        return int(self._lib.tokencert_check_cut_window(r_l, r_r, window_a, window_b)) == 1

    def filter_token_mask_buffers(
        self,
        num_words: int,
        grammar_arr: Any,
        active_arr: Any,
        out_arr: Any,
        *,
        use_avx512: bool = True,
    ) -> int:
        """Zero-copy ctypes array entrypoint for 512-bit AVX-512 token-mask filtering."""
        popcount = ctypes.c_uint64(0)
        fn = (
            self._lib.tokencert_filter_token_mask_avx512
            if use_avx512
            else self._lib.tokencert_filter_token_mask_scalar
        )
        rc = int(fn(num_words, grammar_arr, active_arr, out_arr, ctypes.byref(popcount)))
        if rc < 0:
            raise NativeLibraryError(f"tokencert_filter_token_mask failed with rc={rc}")
        return int(popcount.value)

    def filter_token_mask(
        self,
        grammar_words: Sequence[int],
        active_words: Sequence[int],
        *,
        use_avx512: bool = True,
    ) -> tuple[list[int], int]:
        if len(grammar_words) != len(active_words):
            raise ValueError("grammar_words and active_words must have identical length")
        n = len(grammar_words)
        g_arr = (ctypes.c_uint64 * max(1, n))(*grammar_words)
        a_arr = (ctypes.c_uint64 * max(1, n))(*active_words)
        out_arr = (ctypes.c_uint64 * max(1, n))()
        pop = self.filter_token_mask_buffers(n, g_arr, a_arr, out_arr, use_avx512=use_avx512)
        return [int(out_arr[i]) for i in range(n)], pop

    def masked_weight_sum_u64(
        self,
        allowed_words: Sequence[int],
        weights: Sequence[int],
        vocab_size: int,
    ) -> int:
        n_words = len(allowed_words)
        m_arr = (ctypes.c_uint64 * max(1, n_words))(*allowed_words)
        w_arr = (ctypes.c_uint64 * max(1, vocab_size))(*weights[:vocab_size])
        out_sum = ctypes.c_uint64(0)
        rc = int(
            self._lib.tokencert_masked_weight_sum_u64(
                n_words, m_arr, w_arr, vocab_size, ctypes.byref(out_sum)
            )
        )
        if rc < 0:
            raise NativeLibraryError(f"tokencert_masked_weight_sum_u64 failed with rc={rc}")
        return int(out_sum.value)

    def has_self_pair(self, dictionary: BPEDictionary) -> bool:
        n, lo, ll, ro, rl, syms = _pack_dictionary(dictionary)
        return int(self._lib.tokencert_has_self_pair(n, lo, ll, ro, rl, syms)) == 1

    def bpe_encode_syms(
        self,
        dictionary: BPEDictionary,
        syms: Sequence[int],
    ) -> list[tuple[int, ...]]:
        n, lo, ll, ro, rl, rsyms = _pack_dictionary(dictionary)
        inp_len = len(syms)
        inp_arr = (ctypes.c_uint32 * max(1, inp_len))(*syms)
        out_cap = max(1, inp_len)
        out_lens = (ctypes.c_uint32 * out_cap)()
        out_ntok = ctypes.c_uint32(0)
        rc = int(
            self._lib.tokencert_bpe_encode_lens(
                n,
                lo,
                ll,
                ro,
                rl,
                rsyms,
                inp_len,
                inp_arr,
                out_cap,
                out_lens,
                ctypes.byref(out_ntok),
            )
        )
        if rc != 1:
            raise NativeLibraryError(f"tokencert_bpe_encode_lens failed with rc={rc}")
        tokens: list[tuple[int, ...]] = []
        pos = 0
        for i in range(int(out_ntok.value)):
            tlen = int(out_lens[i])
            tokens.append(tuple(syms[pos : pos + tlen]))
            pos += tlen
        return tokens

    def is_certified_cut(
        self,
        dictionary: BPEDictionary,
        x: Sequence[int],
        y: Sequence[int],
    ) -> bool:
        n, lo, ll, ro, rl, rsyms = _pack_dictionary(dictionary)
        x_arr = (ctypes.c_uint32 * max(1, len(x)))(*x)
        y_arr = (ctypes.c_uint32 * max(1, len(y)))(*y)
        rc = int(
            self._lib.tokencert_is_certified_cut(
                n, lo, ll, ro, rl, rsyms, len(x), x_arr, len(y), y_arr
            )
        )
        return rc == 1

    def check_non_degradation(self, cd: ConstrainedDecodingCert) -> bool:
        n = len(cd.step_masses)
        nums = (ctypes.c_uint64 * max(1, n))(*(z.num for z in cd.step_masses))
        dens = (ctypes.c_uint64 * max(1, n))(*(z.den for z in cd.step_masses))
        rc = int(
            self._lib.tokencert_check_non_degradation(
                1 if cd.ground_truth_in_c else 0,
                cd.p_star.num,
                cd.p_star.den,
                n,
                nums,
                dens,
            )
        )
        return rc == 1

    def check_gad_cert(self, gad: GADCert) -> bool:
        rc = int(
            self._lib.tokencert_check_gad_cert(
                gad.branch_a_valid.num,
                gad.branch_a_valid.den,
                gad.branch_b_valid.num,
                gad.branch_b_valid.den,
                gad.claimed_branch_a.num,
                gad.claimed_branch_a.den,
            )
        )
        return rc == 1

    def check_sym_guards(self, sc: SymGuardCert) -> bool:
        n = len(sc.guards)
        los = (ctypes.c_uint64 * max(1, n))(*(g.lo for g in sc.guards))
        his = (ctypes.c_uint64 * max(1, n))(*(g.hi for g in sc.guards))
        rc = int(
            self._lib.tokencert_check_sym_guards(
                n, los, his, sc.claimed_total, sc.fpras_est, sc.eps_num, sc.eps_den
            )
        )
        return rc == 1

    def check_dred_reuse(self, dred: DRedMeta) -> bool:
        n_deps = len(dred.deps)
        n_dirty = len(dred.dirty)
        deps_arr = (ctypes.c_uint32 * max(1, n_deps))(*dred.deps)
        dirty_arr = (ctypes.c_uint32 * max(1, n_dirty))(*dred.dirty)
        rc = int(
            self._lib.tokencert_check_dred_reuse(
                dred.entry_epoch, dred.live_epoch, n_deps, deps_arr, n_dirty, dirty_arr
            )
        )
        return rc == 1

    def sha256_hex(self, data: bytes) -> str:
        buf = (ctypes.c_uint8 * max(1, len(data))).from_buffer_copy(data if data else b"\x00")
        digest32 = (ctypes.c_uint8 * 32)()
        hex65 = ctypes.create_string_buffer(65)
        rc = int(self._lib.tokencert_sha256(buf, len(data), digest32, hex65))
        if rc != 1:
            raise NativeLibraryError(f"tokencert_sha256 failed with rc={rc}")
        return hex65.value.decode("ascii")

    def check_radius_mode(self, cert: TokenCert, *, use_avx512: bool = True) -> bool:
        rm = cert.radius_mode
        if rm.kind == "finite_dag":
            if rm.pa is None:
                return False
            if self.has_self_pair(cert.dictionary):
                return False
            dag_ok, _ = self.check_product_dag_ranks(rm.pa, rm.ranks, rm.r_l, use_avx512=use_avx512)
            win_ok = self.check_cut_window(rm.r_l, rm.r_r, rm.window_a, rm.window_b)
            return dag_ok and win_ok
        if rm.kind == "infinite_self_pair":
            if len(rm.self_tok) == 0:
                return False
            return any(
                r.left == rm.self_tok and r.right == rm.self_tok for r in cert.dictionary.rules
            )
        if rm.kind == "infinite_cycle":
            if rm.pa is None:
                return False
            return self.check_cycle_witness(rm.pa, rm.cycle_states)
        return False

    def check_token_cert(
        self,
        cert: TokenCert,
        *,
        use_avx512: bool = True,
        verify_digest: bool = True,
    ) -> bool:
        """Full C++20/AVX-512F mirror of Lean 4.37.0 `TokenCert.checkTokenCert`."""
        if verify_digest and cert.digest_sha256 is not None:
            expected_hex = self.sha256_hex(canonical_json_bytes(cert.canonical_payload()))
            if expected_hex != cert.digest_sha256:
                return False
        return (
            self.check_radius_mode(cert, use_avx512=use_avx512)
            and self.is_certified_cut(cert.dictionary, cert.splice_left, cert.splice_right)
            and self.check_non_degradation(cert.cd_cert)
            and self.check_gad_cert(cert.gad_cert)
            and self.check_sym_guards(cert.sym_cert)
            and self.check_dred_reuse(cert.dred)
        )


_SINGLETON: NativeTokenCertCore | None = None


def get_native_core() -> NativeTokenCertCore:
    """Return cached singleton `NativeTokenCertCore` handle."""
    global _SINGLETON
    if _SINGLETON is None:
        _SINGLETON = NativeTokenCertCore()
    return _SINGLETON
