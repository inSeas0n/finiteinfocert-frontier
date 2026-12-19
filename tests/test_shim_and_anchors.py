"""Law 5A1 drop-in shim, CLI, and read-only Channel-1 anchor audit tests."""

from __future__ import annotations

import json
import tempfile
from fractions import Fraction
from pathlib import Path

import pytest

from finiteinfocert.cli import main as cli_main
from finiteinfocert.ir import FiniteInfoViolationError, MetaVLFCert, TensorRMCert
from finiteinfocert.local_anchor_audit import run_channel1_anchor_audits
from finiteinfocert.shim import CertifiedBlocklengthGuard, finiteinfo_guard


def test_finiteinfo_guard_decorator_allows_valid_and_blocks_invalid() -> None:
    called = 0

    @finiteinfo_guard("FI5")
    def decode_tensor(cert: TensorRMCert) -> int:
        nonlocal called
        called += 1
        return cert.adv_errors_claim

    valid = TensorRMCert(
        r=1, m=3, h=1, erasure_count_claim=3, tensor_dists=(4, 4, 4), adv_errors_claim=7
    )
    assert decode_tensor(valid) == 7
    assert called == 1

    bad = TensorRMCert(
        r=1, m=3, h=1, erasure_count_claim=3, tensor_dists=(4, 4, 4), adv_errors_claim=8
    )
    with pytest.raises(FiniteInfoViolationError) as exc_info:
        decode_tensor(bad)
    assert exc_info.value.code == "tensor_adversarial_radius_breach"
    assert called == 1  # Underlying function never ran


def test_certified_blocklength_guard_context_manager() -> None:
    valid = MetaVLFCert(
        P=(Fraction(1, 2), Fraction(1, 2)),
        Q=(Fraction(1, 4), Fraction(3, 4)),
        M=2,
        kM=1,
        eps=Fraction(1, 4),
        delta=Fraction(1, 2),
        gamma=Fraction(1, 1),
        C=Fraction(1, 2),
        C1=Fraction(1, 1),
    )
    with CertifiedBlocklengthGuard(require_simplex=True) as guard:
        res = guard.check("FI1", valid)
        assert res.accepted is True
        assert guard.accepted_count == 1
        assert guard.rejected_count == 0


def test_channel1_anchor_audits_live_and_ci_fallback(monkeypatch: pytest.MonkeyPatch) -> None:
    # Default run (live_readonly on workstation, synthetic_ci_fallback on Linux CI)
    rep = run_channel1_anchor_audits()
    assert rep["external_writes"] == 0
    assert rep["all_passed"] is True
    assert len(rep["sibling_json_audits"]) == 5

    # Explicit CI fallback test when sibling paths do not exist
    with tempfile.TemporaryDirectory() as td:
        monkeypatch.setenv("FINITEINFOCERT_SIBLING_ROOT", td)
        monkeypatch.setenv("FINITEINFOCERT_EV_DB", str(Path(td) / "missing.sqlite"))
        fb = run_channel1_anchor_audits()
        assert fb["external_writes"] == 0
        assert fb["all_passed"] is True
        assert all(a["mode"] == "synthetic_ci_fallback" for a in fb["sibling_json_audits"])
        assert fb["ev_calibration_audit"]["mode"] == "synthetic_ci_fallback"


def test_cli_subcommands(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli_main(["info"]) == 0
    out_info = json.loads(capsys.readouterr().out)
    assert out_info["package"] == "finiteinfocert"
    assert out_info["version"] == "1.0.0"

    assert cli_main(["verify-golden"]) == 0
    out_gv = json.loads(capsys.readouterr().out)
    assert out_gv["parity_100pct"] is True

    assert cli_main(["audit-anchors"]) == 0
    out_anc = json.loads(capsys.readouterr().out)
    assert out_anc["all_passed"] is True

    with tempfile.TemporaryDirectory() as td:
        cert_file = Path(td) / "fi5.json"
        cert_file.write_text(
            json.dumps(
                {
                    "r": 1,
                    "m": 3,
                    "h": 1,
                    "erasure_count_claim": 3,
                    "tensor_dists": [4, 4, 4],
                    "adv_errors_claim": 7,
                }
            ),
            encoding="utf-8",
        )
        assert cli_main(["verify-cert", "--pillar", "FI5", "--file", str(cert_file)]) == 0
        out_cert = json.loads(capsys.readouterr().out)
        assert out_cert["accepted"] is True
