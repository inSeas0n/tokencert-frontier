<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="tokencert-frontier — Verified Results Overview" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar II · Silicon & ML](https://jordanendres.com/systems) · `LLM Runtime & Inference` · Related: [`SphereLUT`](https://github.com/inSeas0n/SphereLUT) · [`cover-ttc`](https://github.com/inSeas0n/cover-ttc) · [`dred-egglog`](https://github.com/inSeas0n/dred-egglog) · [`grassmann-lora`](https://github.com/inSeas0n/grassmann-lora) · [Agent Index](llms.txt) · [Full Catalog](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

> **Preprint (7 pp, CC-BY-4.0):** [Monograph & BibTeX](https://jordanendres.com/papers/tokencert-frontier) · [Preprint PDF](https://jordanendres.com/papers/tokencert-frontier.pdf) · TeX in [`paper/`](paper/main.tex)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25314306.svg)](https://doi.org/10.5281/zenodo.25314306)

# TokenCert (`v1.0.0`)

**Proof-Carrying BPE Left-Ripple Lookbehind Radius, Safe Streaming Cut Splicing & Grammar-Aligned Constrained-Decoding Certifier**

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.

---

## Overview

`TokenCert v1.0.0` is a strictly CPU-only (`0 B` GPU), proof-carrying formal verification and runtime certification suite closing five foundational tokenizer & constrained-decoding hazards:

1. **BPE Self-Pair Infinite Left-Ripple (`TC1a` / `BUG1`, `arXiv:2611.13061`):** Proves that any effective self-pair merge rule $(t, t) \to tt$ (present from merge `#1` in `cl100k`/`o200k`/`Llama 3` and merge `#42` in `GPT-2`) induces strictly disjoint even/odd internal boundaries across arbitrarily long spans $t^{2K}$ vs. $t \cdot t^{2K}$, refuting every fixed-lookbehind window $L$.
2. **Disjoint-Boundary Product-Automaton Origin Radius & Dense Cut Windows (`TC2a`, `TC2b` / `BUG2`, `arXiv:2611.13061`):** Certifies finite origin radius $R_L$ via strict topological DAG ranks ($\mathrm{rank}[u] < \mathrm{rank}[v] \le R_L$) over $\mathcal{P}_D$, emits explicit periodic cycle witnesses for non-ordering dictionaries (e.g., `[("ab","a"), ("a","b")]` with zero self-pairs), and enforces dense streaming synchronization windows $W \ge R_L + R_R + 1$.
3. **Certified Streaming Cut-Point Splicing (`TC3a` / `BUG3`):** Proves bit-exact $\mathrm{BPE}_D(x \cdot y) = \mathrm{BPE}_D(x) \mathbin{\Vert} \mathrm{BPE}_D(y)$ across certified cut boundaries and blocks uncertified KV-cache / RAG chunk splices fail-closed.
4. **Constrained-Decoding Non-Degradation & Grammar-Aligned Decoding (`TC4a`, `TC4b` / `BUG4a`, `BUG4b`, `arXiv:2610.35328` & `arXiv:2405.21047`):** Certifies exact rational non-degradation $P_{\mathcal{C}}(Y^{\ast}) = P_\theta(Y^{\ast}) / \prod_t Z_t \ge P_\theta(Y^{\ast})$ across `+FC`/`+VC`/`+RC` tiers, rejects dead-end prefixes ($Z_t = 0$) and excluded ground truth ($Y^{\ast} \notin \mathcal{Y}_C$), and enforces exact bottom-up suffix-mass GAD conditional odds preservation (catching the `3x` naive local stepwise masking bias `1/2` vs. true `1/6`).
5. **Symbolic-NFA Disjoint-Guard Counting & Incremental `DRed` Caching (`TC5` / `BUG5`, `arXiv:2611.37245`):** Enforces pairwise disjoint transition guards so additive cardinality counts never double-count, verifies exact integer `(1 ± ε)` FPRAS envelopes, and incrementally re-certifies only dependency-affected BPE/schema entries in $O(\delta)$ with `0` stale certificates.

---

## Verification & Benchmark Receipts (`v1.0.0`, Strictly `0 B` GPU)

| Verification Layer | Verified Result | Details |
| :--- | :---: | :--- |
| **Pure-`Init` Lean `4.37.0` Proof Tower** | **`67 / 67` Theorems PASS** | `5` modules (`lean/TokenCert/*.lean`), `0` Mathlib, `0 sorryAx`, `0 native_decide`, `0 bv_decide`, `0 grind`, **`0 Classical.choice`** audited via `VerifyAxioms.lean` (`-D warningAsError=true -D warn.sorry=true`) |
| **Lean Negative Controls** | **`10 / 10` Fail (`rc = 1`)** | `lean/neg/neg_01..neg_10.lean` fail strictly on kernel elaboration (`0` missing-import or syntax errors) |
| **Z3 `5.5.0` Symbolic Suite** | **`18 / 18` PASS** | `TC1a`–`TC5` (`SAT` anti-vacuity + `UNSAT` negation) + `BUG1`–`BUG5` concrete witnesses + automated DAG rank synthesis, UNSAT cycle-core extraction & splice counterexample synthesis |
| **4-Way Semantic-Fidelity Parity** | **`100%` (`0` Mismatches)** | `Lean 4.37.0 golden_vectors.json` ↔ `C++20/AVX-512F DLL` ↔ `Pure-Python Mirror` ↔ `Live BPE Fuzzer & Grammar-Tree Sampler` (3-way SHA-256 bit-exact; `0` desyncs across `2,364` fuzzed certified cuts) |
| **Cohort A Canonical Suite** | **`24 / 24` PASS** | Finite DAGs, `GPT-2 #42`, `cl100k`/`o200k`/`Llama 3 #1`, non-ordering 2/3-cycles, `BUG3`, `+FC`/`+VC`/`GAD 3x bias`, `SymNFA` disjoint & `BUG5` rejection |
| **Cohort B Channel-1 Hippo Audit** | **`0` Certified Desyncs** | Modeled read-only Markdown/Code RAG chunking: `19` naive fixed-window splice desyncs eliminated (`137 / 137` certified cuts bit-exact); `128K`-vocab JSON-schema masks verified |
| **Cohort B Ryzen 7 9800X3D AVX-512** | **`106.1x` DAG / `88.1x` Mask** | Product-DAG `65,539`-edge check: `32.18 µs` (`106.05x` vs Python); `131,264`-bit (`128K`-vocab + tail) token-mask filter & `vpopcntq`: `1.058 µs` (`124.13 Gtokens/s`, `88.11x` vs Python, `1.41x` vs scalar) |
| **Cohort C `DRed` Incremental Scaling** | **`53.4x` (64) / `118.3x` (128)** | `δ = 1` delta re-cert: `25.2 µs` vs `1,345.6 µs` (`64` rules) and `25.6 µs` vs `3,027.3 µs` (`128` rules); `0` stale certificates served |
| **Cohort C Adversarial Red-Team** | **`12 / 12` Blocked (`py + mcp`)** | `ATK-01..ATK-12` all fail closed across both Python shims and the strict JSON-RPC 2.0 CLI/MCP adapter |
| **Pytest, Ruff & Ty Hygiene** | **`21 / 21` PASS, `0` Diagnostics** | `ruff check .` clean, `ty check` clean, `pytest -v` all green |

---

## Quick Start

### 1. Environment Setup (CPU-Only)

```powershell
$env:CUDA_VISIBLE_DEVICES = '-1'
$env:PYTHONUTF8 = '1'
uv sync --python 3.15
```

### 2. Verify Lean `4.37.0` Proof Tower & Emit Golden Vectors (Sequential)

```powershell
lake -d lean build TokenCert
lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean
lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run lean/EmitGoldenVectors.lean
```

### 3. Compile Zero-Dependency C++20 / AVX-512F Core DLL (Windows MSVC)

```powershell
cmd /c '"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul && cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /EHsc /LD /W3 /Fo:artifacts\build\tokencert_core.obj csrc\tokencert_core.cpp /Fe:artifacts\build\tokencert_core.dll /link /IMPLIB:artifacts\build\tokencert_core.lib'
```

### 4. Run Z3 Suite, 3-Cohort Benchmarks & Full Test Suite

```powershell
uv run --no-sync python proofs/symbolic/verify_tokencert_z3.py
uv run --no-sync python bench/run_all_cohorts.py
uv run --no-sync python -m pytest -v
uv run --no-sync ruff check .
uv run --no-sync ty check
```

---

## Drop-In Python Shim & CLI / MCP Usage

```python
from tokencert import (
    BPEDictionary,
    certify_constrained_mask,
    certify_dictionary,
    cl100k_selfpair_prefix_dict,
    find_cut_points,
    safe_splice,
)

# 1. Certify dictionary radius (catches cl100k/GPT-2 self-pair infinite left-ripple!)
cl100k_cert = certify_dictionary(cl100k_selfpair_prefix_dict())
assert cl100k_cert.radius_mode.kind == "infinite_self_pair"

# 2. Fail-closed streaming chunk splice (raises UncertifiedSpliceError on BUG3 splits)
d = BPEDictionary.from_str_merges([("a", "b"), ("b", "c")])
cuts = find_cut_points(d, "abc\nabc")
tokens, certified = safe_splice(d, "abc\n", "abc", enforce_certified_cut=True)

# 3. 512-bit AVX-512 constrained-decoding mask & 2610.35328 non-degradation gate
mask_res = certify_constrained_mask([0xFF00], [0xFFFF], ground_truth_in_c=True)
assert mask_res.accepted and mask_res.allowed_popcount == 8
```

```powershell
# CLI verification & stdio JSON-RPC 2.0 MCP server
uv run --no-sync python -m tokencert verify-golden
uv run --no-sync python -m tokencert check-cert path/to/cert.json
uv run --no-sync python -m tokencert mcp-serve
```

---

## Repository Structure

- `lean/` — Pure-`Init` Lean `4.37.0` 5-module proof tower (`TokenCert/*.lean`), `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, and `10` kernel-elaboration negative controls (`lean/neg/`).
- `proofs/symbolic/verify_tokencert_z3.py` — Z3 `5.5.0` symbolic verification & synthesis suite (`TC1a`–`TC5`, `BUG1`–`BUG5`).
- `csrc/tokencert_core.{h,cpp}` — Zero-dependency C++20 / AVX-512F + VPOPCNTDQ checker DLL (`tokencert_core.dll`) with frozen C-ABI.
- `src/tokencert/` — TokenIR, canonical & min-rank BPE engine, product-automaton builder, untrusted synthesizer, zero-TCB checker mirror, GAD verifier, disjoint-guard symbolic-NFA counter, incremental `DRed` cache, live prepend-fuzzer & grammar-tree sampler oracle, ctypes bridge, drop-in shim, CLI/MCP adapter, and 4-way differential verifier.
- `bench/` — Cohort A (`4-way parity + 24 benchmarks`), Cohort B (`Channel-1 read-only Hippo/schema audit + AVX-512F microbenchmarks`), Cohort C (`DRed 64/128 scaling + 12/12 red-team matrix`), and `run_all_cohorts.py`.
- `tests/` — 7-module `pytest` verification suite (`21` tests).
- `artifacts/` — Lean-emitted `golden_vectors.json` + `.sha256` and `phase1_report.json`.

---

## License & Author

- **Code:** [MIT License](LICENSE)
- **Formal Proofs (`lean/`) & Golden Vectors (`artifacts/golden_vectors.*`):** [CC0-1.0 Public Domain Dedication](LICENSE-DATA-CC0)
- **Author:** Jordan D. Endres — Independent Researcher · ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X) · [jordanendres.com](https://jordanendres.com) · [github.com/inSeas0n/tokencert-frontier](https://github.com/inSeas0n/tokencert-frontier)
- **AI Assistance:** Built and formally verified with AI engineering assistance from **Gemini 4 Neon xHigh**; all theorems, proofs, C++20 kernels, and tests were mechanically verified by Lean `4.37.0`, Z3, MSVC, and pytest.
