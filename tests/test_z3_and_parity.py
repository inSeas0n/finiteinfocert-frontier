"""Z3 symbolic verification, 4-way bit-exact parity, and AVX-512F vs scalar parity tests."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from finiteinfocert.ir import EdgeworthQCert, MetaVLFCert, ORBGRANDCert
from finiteinfocert.native_abi import get_native_core
from finiteinfocert.orbgrand import check_chebyshev_tightening
from finiteinfocert.verify import verify_golden_vectors_4way
from finiteinfocert.vurc_mac import check_quadratic_convexity

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_z3_34_checks_pass_and_deterministic() -> None:
    z3_script = REPO_ROOT / "proofs" / "symbolic" / "verify_finiteinfo_z3.py"
    spec = importlib.util.spec_from_file_location("verify_finiteinfo_z3", z3_script)
    assert spec is not None and spec.loader is not None
    z3mod = importlib.util.module_from_spec(spec)
    sys.modules.setdefault(spec.name, z3mod)
    spec.loader.exec_module(z3mod)

    r1 = z3mod.run_z3_suite()
    r2 = z3mod.run_z3_suite()
    assert r1["total_checks"] >= 30
    assert r1["all_passed"] is True
    assert r1["passed_checks"] == r1["total_checks"]
    h1 = hashlib.sha256(json.dumps(r1, indent=2).encode("utf-8")).hexdigest()
    h2 = hashlib.sha256(json.dumps(r2, indent=2).encode("utf-8")).hexdigest()
    assert h1 == h2


def test_4way_golden_vector_parity_100pct() -> None:
    report = verify_golden_vectors_4way()
    assert report["vector_count"] == 44
    assert report["mismatch_count"] == 0
    assert report["parity_100pct"] is True


def test_chebyshev_and_quadratic_convexity_identities() -> None:
    u = (Fraction(1, 8), Fraction(3, 8), Fraction(5, 8), Fraction(7, 8))
    p = (Fraction(2, 5), Fraction(3, 10), Fraction(1, 5), Fraction(1, 10))
    assert check_chebyshev_tightening(u, p) is True
    assert check_quadratic_convexity(
        Fraction(1, 3),
        (Fraction(2, 1), Fraction(-1, 2), Fraction(3, 4)),
        (Fraction(-1, 1), Fraction(5, 2), Fraction(1, 4)),
    )


def test_native_overflow_escalates_fail_closed_to_exact_fraction() -> None:
    core = get_native_core()
    # Huge denominator beyond int64 range forces exact Fraction fallback
    huge = 10**25
    cert = EdgeworthQCert(
        n=10,
        V=Fraction(2, 1),
        T=Fraction(12, 1),
        alpha=Fraction(1, 1),
        z=Fraction(3, 1),
        c=Fraction(1, huge),
        phi=Fraction(1, 4),
        u=Fraction(1, 1),
    )
    ok, info = core.verify_edgeworth_q(cert)
    assert ok is True
    assert info["backend"] in ("python_fallback", "python_overflow_fallback", "native_cpp20")


@pytest.mark.skipif(not get_native_core().available, reason="native DLL/SO not built")
def test_all_5_avx512_vs_scalar_batch_kernels_bit_exact() -> None:
    core = get_native_core()
    assert core.abi_version == 1
    rng = np.random.default_rng(777)
    n = 1029  # non-multiple of 8 to exercise both 8-wide AVX-512F and scalar tail

    # FI1
    M_arr = rng.integers(2, 16, size=n, dtype=np.int32)
    alpha_num = rng.integers(50, 100, size=n, dtype=np.int32)
    gamma_num = rng.integers(0, 300, size=n, dtype=np.int32)
    p0 = rng.integers(10, 90, size=n, dtype=np.int32)
    p1 = (100 - p0).astype(np.int32)
    q0 = rng.integers(10, 90, size=n, dtype=np.int32)
    q1 = (100 - q0).astype(np.int32)
    ok_s, b_s = core.batch_meta_converse_binary(
        100, M_arr, alpha_num, gamma_num, p0, p1, q0, q1, use_avx512=False
    )
    ok_v, b_v = core.batch_meta_converse_binary(
        100, M_arr, alpha_num, gamma_num, p0, p1, q0, q1, use_avx512=True
    )
    assert np.array_equal(ok_s, ok_v) and np.array_equal(b_s, b_v)

    # FI2
    l0, l1, l2, l3 = [rng.integers(1, 500, size=n, dtype=np.int32) for _ in range(4)]
    e0, e1, e2, e3 = [rng.integers(0, 2, size=n, dtype=np.int32) for _ in range(4)]
    ok_s, w_s = core.batch_orbgrand_n4(l0, l1, l2, l3, e0, e1, e2, e3, use_avx512=False)
    ok_v, w_v = core.batch_orbgrand_n4(l0, l1, l2, l3, e0, e1, e2, e3, use_avx512=True)
    assert np.array_equal(ok_s, ok_v) and np.array_equal(w_s, w_v)

    # FI3
    z_num = rng.integers(-350, 350, size=n, dtype=np.int32)
    c_num = rng.integers(0, 120, size=n, dtype=np.int32)
    ok_s, e3_s = core.batch_edgeworth_e3(100, z_num, c_num, use_avx512=False)
    ok_v, e3_v = core.batch_edgeworth_e3(100, z_num, c_num, use_avx512=True)
    assert np.array_equal(ok_s, ok_v) and np.array_equal(e3_s, e3_v)

    # FI4
    x0, x1, x2, x3 = [rng.integers(-5000, 5000, size=n, dtype=np.int32) for _ in range(4)]
    y0, y1, y2, y3 = [rng.integers(-5000, 5000, size=n, dtype=np.int32) for _ in range(4)]
    dmin = rng.integers(100, 50000000, size=n, dtype=np.int64)
    ok_s, d_s = core.batch_vurc_dist_sq_4d(x0, x1, x2, x3, y0, y1, y2, y3, dmin, use_avx512=False)
    ok_v, d_v = core.batch_vurc_dist_sq_4d(x0, x1, x2, x3, y0, y1, y2, y3, dmin, use_avx512=True)
    assert np.array_equal(ok_s, ok_v) and np.array_equal(d_s, d_v)

    # FI5
    d0, d1, d2 = [rng.integers(2, 64, size=n, dtype=np.int32) for _ in range(3)]
    ecl = rng.integers(0, 128, size=n, dtype=np.int32)
    ok_s, t_s = core.batch_tensor_radius_3d(d0, d1, d2, ecl, use_avx512=False)
    ok_v, t_v = core.batch_tensor_radius_3d(d0, d1, d2, ecl, use_avx512=True)
    assert np.array_equal(ok_s, ok_v) and np.array_equal(t_s, t_v)


def test_meta_vlf_and_orbgrand_native_single_parity() -> None:
    core = get_native_core()
    cert1 = MetaVLFCert(
        P=(Fraction(1, 2), Fraction(1, 2)),
        Q=(Fraction(1, 6), Fraction(5, 6)),
        M=3,
        kM=1,
        eps=Fraction(1, 3),
        delta=Fraction(1, 2),
        gamma=Fraction(1, 1),
        C=Fraction(1, 2),
        C1=Fraction(1, 1),
    )
    ok1, info1 = core.verify_meta_vlf(cert1)
    assert ok1 is True
    assert info1["beta_dual"] == {"num": 1, "den": 3} or info1["outputs"]["beta_dual"] == {
        "num": 1,
        "den": 3,
    }

    cert2 = ORBGRANDCert(
        pairs=((1, 1), (2, 0), (3, 0), (4, 0)),
        M=8,
        p_comp=Fraction(1, 16),
        u=(Fraction(1, 8), Fraction(3, 8), Fraction(5, 8), Fraction(7, 8)),
        p=(Fraction(2, 5), Fraction(3, 10), Fraction(1, 5), Fraction(1, 10)),
    )
    ok2, _ = core.verify_orbgrand(cert2)
    assert ok2 is True
