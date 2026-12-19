"""Cohort C adversarial red-team matrix (ATK-01..ATK-12, 0 FN / 0 FP) and edge-case fuzz."""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

import pytest

from finiteinfocert.ir import FiniteInfoViolationError, MetaVLFCert, parse_strict_json
from finiteinfocert.shim import certify_json_payload

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_all_12_red_team_attacks_blocked_zero_fn_zero_fp() -> None:
    bench_script = REPO_ROOT / "bench" / "run_all_suites.py"
    spec = importlib.util.spec_from_file_location("run_all_suites", bench_script)
    assert spec is not None and spec.loader is not None
    bench_mod = importlib.util.module_from_spec(spec)
    sys.modules.setdefault(spec.name, bench_mod)
    spec.loader.exec_module(bench_mod)

    res = bench_mod.run_cohort_c()
    assert res["total_attacks"] == 12
    assert res["blocked_exact_code"] == 12
    assert res["false_negatives"] == 0
    assert res["false_positives"] == 0
    assert res["all_passed"] is True


def test_strict_json_rejects_nan_inf_unknown_key_and_2p53_cliff() -> None:
    # NaN / Infinity
    for bad in ("NaN", "Infinity", "-Infinity"):
        with pytest.raises(FiniteInfoViolationError) as exc:
            parse_strict_json(f'{{"x": {bad}}}')
        assert exc.value.code == "strict_schema_or_digest_tamper"

    # Unknown JSON key
    with pytest.raises(FiniteInfoViolationError) as exc:
        MetaVLFCert.from_dict(
            {
                "P": [{"num": 1, "den": 2}],
                "Q": [{"num": 1, "den": 2}],
                "M": 2,
                "kM": 1,
                "eps": {"num": 0, "den": 1},
                "delta": {"num": 0, "den": 1},
                "gamma": {"num": 1, "den": 1},
                "C": {"num": 1, "den": 2},
                "C1": {"num": 1, "den": 1},
                "rogue_key": 1,
            }
        )
    assert exc.value.code == "strict_schema_or_digest_tamper"

    # 2^53 safe JSON integer cliff
    with pytest.raises(FiniteInfoViolationError) as exc:
        certify_json_payload(
            "FI5",
            json.dumps(
                {
                    "r": 1,
                    "m": 3,
                    "h": 1,
                    "erasure_count_claim": 3,
                    "tensor_dists": [4, 4, 1 << 53],
                    "adv_errors_claim": 1,
                }
            ),
        )
    assert exc.value.code == "strict_schema_or_digest_tamper"

    # Float64 -1e-12 deep-tail Edgeworth mirage rejected fail-closed
    with pytest.raises(FiniteInfoViolationError) as exc:
        certify_json_payload(
            "FI3",
            '{"n":12,"V":{"num":9,"den":25},"T":{"num":972,"den":3125},'
            '"alpha":{"num":4,"den":5},"z":-2.5,"c":0.77,"phi":0.4,"u":1}',
        )
    assert exc.value.code == "exact_rational_simplex_or_tail_forgery"
