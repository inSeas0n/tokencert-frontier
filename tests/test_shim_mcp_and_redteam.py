"""Tests for Drop-In Shim, JSON-RPC 2.0 MCP Adapter, CLI, and 12/12 Red-Team Matrix."""

from __future__ import annotations

import json
import math
from pathlib import Path

from bench.cohort_c_dred_and_redteam import run_cohort_c

from tokencert.mcp_adapter import dispatch_mcp_request
from tokencert.mcp_adapter import main as cli_main


def test_mcp_initialize_and_tools_list() -> None:
    init_resp = dispatch_mcp_request({"jsonrpc": "2.0", "id": 1, "method": "initialize"})
    assert init_resp["result"]["serverInfo"]["name"] == "tokencert"

    list_resp = dispatch_mcp_request({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    names = {t["name"] for t in list_resp["result"]["tools"]}
    assert "tokencert_check_cert" in names
    assert "tokencert_safe_splice" in names
    assert "tokencert_verify_golden" in names


def test_mcp_envelope_meta_allowed_but_unknown_keys_and_nan_rejected() -> None:
    # _meta and toolSummary are explicitly permitted at MCP envelope level
    ok_resp = dispatch_mcp_request(
        {
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "tokencert_check_dred",
                "arguments": {
                    "dred": {"entry_epoch": 2, "live_epoch": 2, "deps": [0], "dirty": []},
                    "_meta": {"trace": "test"},
                    "toolSummary": "DRed freshness check",
                },
            },
        }
    )
    assert "error" not in ok_resp
    assert ok_resp["result"]["structuredContent"]["accepted"] is True

    # Unknown argument key rejected fail-closed
    bad_key_resp = dispatch_mcp_request(
        {
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "tokencert_check_dred",
                "arguments": {
                    "dred": {"entry_epoch": 2, "live_epoch": 2, "deps": [0], "dirty": []},
                    "evil_extra": 1,
                },
            },
        }
    )
    assert "error" in bad_key_resp

    # Non-finite float (NaN) rejected fail-closed
    nan_resp = dispatch_mcp_request(
        {
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "tokencert_check_dred",
                "arguments": {"dred": {"entry_epoch": math.nan, "live_epoch": 2, "deps": [], "dirty": []}},
            },
        }
    )
    assert "error" in nan_resp


def test_cli_verify_golden_and_check_cert(tmp_path: Path) -> None:
    assert cli_main(["verify-golden"]) == 0

    # Check valid golden cert file via CLI
    golden = json.loads(
        (Path(__file__).resolve().parents[1] / "artifacts" / "golden_vectors.json").read_text(
            encoding="utf-8"
        )
    )
    valid_cert = golden["token_cert_vectors"][0]
    p_valid = tmp_path / "valid_cert.json"
    p_valid.write_text(json.dumps(valid_cert), encoding="utf-8")
    assert cli_main(["check-cert", str(p_valid)]) == 0

    # Check rejected adversarial cert via CLI returns exit code 1
    bad_cert = golden["token_cert_vectors"][3]
    p_bad = tmp_path / "bad_cert.json"
    p_bad.write_text(json.dumps(bad_cert), encoding="utf-8")
    assert cli_main(["check-cert", str(p_bad)]) == 1


def test_redteam_12_of_12_blocked_across_python_and_mcp() -> None:
    report = run_cohort_c()
    assert report["passed"] is True
    rt = report["redteam_matrix"]
    assert rt["python_blocked"] == 12
    assert rt["mcp_blocked"] == 12
    assert rt["both_blocked"] == 12
    assert rt["total_attacks"] == 12
    for atk in rt["attacks"]:
        assert atk["both_blocked"] is True, f"Attack not blocked on both layers: {atk}"
