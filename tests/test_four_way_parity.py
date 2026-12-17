"""4-Way Semantic-Fidelity Parity Tests (Lean 4.37.0 <-> C++20/AVX-512F <-> Python <-> Fuzzer)."""

from __future__ import annotations

from pathlib import Path

from tokencert.verify import default_golden_dir, verify_golden_vectors_four_way


def test_four_way_golden_vectors_bit_exact() -> None:
    rep = verify_golden_vectors_four_way()
    assert rep.passed is True, f"4-way mismatches: {rep.mismatches}"
    assert rep.sha256_file_match is True
    assert rep.lean_version == "4.37.0"
    assert rep.sha256_vectors_checked >= 3
    assert rep.bpe_vectors_checked >= 8
    assert rep.selfpair_vectors_checked >= 3
    assert rep.product_dag_vectors_checked >= 7
    assert rep.token_cert_vectors_checked >= 13
    assert rep.fuzzer_certified_desyncs == 0
    assert rep.gad_rejection_max_err < 0.025
    assert rep.gad_local_bias_ratio > 2.7
    assert rep.mismatches == ()


def test_tampered_golden_sha_detected_fail_closed(tmp_path: Path) -> None:
    art = default_golden_dir()
    tampered_json = tmp_path / "golden_vectors.json"
    tampered_sha = tmp_path / "golden_vectors.sha256"
    raw = (art / "golden_vectors.json").read_text(encoding="utf-8")
    # Flip a single character inside the JSON file while keeping original Lean SHA-256
    tampered_json.write_text(raw + " ", encoding="utf-8")
    tampered_sha.write_text((art / "golden_vectors.sha256").read_text(encoding="utf-8"), encoding="utf-8")

    rep = verify_golden_vectors_four_way(
        golden_json_path=tampered_json, golden_sha_path=tampered_sha
    )
    assert rep.passed is False
    assert rep.sha256_file_match is False
    assert any("golden_file_sha_mismatch" in m for m in rep.mismatches)
