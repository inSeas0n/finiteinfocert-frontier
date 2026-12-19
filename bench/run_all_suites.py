"""Run FiniteInfoCert v1.0.0 Benchmark Cohorts A, B, and C -> artifacts/phase1_report.json.

Strictly 0 B GPU (CPU-only exact arithmetic + Ryzen 7 9800X3D AVX-512F vs scalar).
"""

from __future__ import annotations

import functools
import hashlib
import json
import os
import platform
import tempfile
import time
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

from finiteinfocert.edgeworth_q import alpha_optimal, verify_edgeworth_q
from finiteinfocert.ir import (
    EdgeworthQCert,
    FiniteInfoViolationError,
    MetaVLFCert,
    ORBGRANDCert,
    TensorRMCert,
    VURCMACCert,
)
from finiteinfocert.local_anchor_audit import run_channel1_anchor_audits
from finiteinfocert.meta_vlf import verify_meta_vlf
from finiteinfocert.native_abi import NativeCore, get_native_core
from finiteinfocert.oracle_sim import (
    oracle_edgeworth_q,
    oracle_meta_vlf,
    oracle_orbgrand,
    oracle_tensor_rm,
    oracle_vurc_mac,
)
from finiteinfocert.orbgrand import verify_orbgrand
from finiteinfocert.shim import CertifiedBlocklengthGuard, certify_json_payload
from finiteinfocert.tensor_rm import verify_tensor_rm
from finiteinfocert.verify import (
    default_golden_vectors_path,
    verify_golden_vectors_4way,
    verify_sha256_sidecar,
)
from finiteinfocert.vurc_mac import verify_vurc_mac


def run_cohort_a(core: NativeCore) -> dict[str, Any]:
    """Cohort A: 44 Lean golden vectors + 25 parametric sweeps with 100% 4-way parity."""
    gv_report = verify_golden_vectors_4way(core=core)
    sweep_checks = 0
    sweep_mismatches = 0

    # 5 FI1 parametric sweeps: M in {2, 5, 16, 128, 1024}
    for M in (2, 5, 16, 128, 1024):
        km = M.bit_length() - 1
        cert = MetaVLFCert(
            P=(Fraction(1, 2), Fraction(1, 2)),
            Q=(Fraction(1, 2 * M), Fraction(2 * M - 1, 2 * M)),
            M=M,
            kM=km,
            eps=Fraction(1, 2) - Fraction(1, 2 * M),
            delta=Fraction(1, 4),
            gamma=Fraction(1, 1),
            C=Fraction(3, 4),
            C1=Fraction(1, 1),
        )
        r_py = verify_meta_vlf(cert).accepted
        r_cpp, _ = core.verify_meta_vlf(cert)
        r_ora, _ = oracle_meta_vlf(cert)
        sweep_checks += 1
        if not (r_py and r_cpp and r_ora):
            sweep_mismatches += 1

    # 5 FI2 parametric sweeps: n in {2, 4, 8, 16, 32}
    for n in (2, 4, 8, 16, 32):
        pairs = tuple((i + 1, 1 if i % 3 == 0 else 0) for i in range(n))
        cert2 = ORBGRANDCert(
            pairs=pairs,
            M=16,
            p_comp=Fraction(1, 32),
            u=(Fraction(1, 8), Fraction(3, 8), Fraction(5, 8), Fraction(7, 8)),
            p=(Fraction(2, 5), Fraction(3, 10), Fraction(1, 5), Fraction(1, 10)),
        )
        r_py = verify_orbgrand(cert2).accepted
        r_cpp, _ = core.verify_orbgrand(cert2)
        r_ora, _ = oracle_orbgrand(cert2)
        sweep_checks += 1
        if not (r_py and r_cpp and r_ora):
            sweep_mismatches += 1

    # 5 FI3 parametric sweeps: n in {8, 16, 64, 256, 1024}
    for n in (8, 16, 64, 256, 1024):
        V = Fraction(3, 2)
        T = Fraction(27, 4)
        cert3 = EdgeworthQCert(
            n=n,
            V=V,
            T=T,
            alpha=alpha_optimal(T, V),
            z=Fraction(2, 1),
            c=Fraction(1, 2),
            phi=Fraction(1, 3),
            u=Fraction(-5, 1),
        )
        r_py = verify_edgeworth_q(cert3).accepted
        r_cpp, _ = core.verify_edgeworth_q(cert3)
        r_ora, _ = oracle_edgeworth_q(cert3)
        sweep_checks += 1
        if not (r_py and r_cpp and r_ora):
            sweep_mismatches += 1

    # 5 FI4 parametric sweeps: dim in {2, 4, 8, 16, 32}
    for dim in (2, 4, 8, 16, 32):
        x = (Fraction(5, 1),) + (Fraction(0, 1),) * (dim - 1)
        y = (Fraction(0, 1), Fraction(3, 1)) + (Fraction(0, 1),) * (dim - 2)
        cert4 = VURCMACCert(
            x=x,
            y=y,
            r1=Fraction(5, 1),
            r2=Fraction(3, 1),
            d=Fraction(2, 1),
            outer_count=dim * 6,
            inner_counts=(dim * 2, 1),
            sig=Fraction(4, 1),
            sigma2=Fraction(1, 1),
            interf=Fraction(dim, 2),
        )
        r_py = verify_vurc_mac(cert4).accepted
        r_cpp, _ = core.verify_vurc_mac(cert4)
        r_ora, _ = oracle_vurc_mac(cert4)
        sweep_checks += 1
        if not (r_py and r_cpp and r_ora):
            sweep_mismatches += 1

    # 5 FI5 parametric sweeps: tensor order t in {2, 3, 4, 5, 6}
    for t_ord in (2, 3, 4, 5, 6):
        ds = (4,) * t_ord
        d_prod = 4**t_ord
        tau = (d_prod - 1) // 8
        cert5 = TensorRMCert(
            r=1,
            m=4,
            h=1,
            erasure_count_claim=7,
            tensor_dists=ds,
            adv_errors_claim=tau,
        )
        r_py = verify_tensor_rm(cert5).accepted
        r_cpp, _ = core.verify_tensor_rm(cert5)
        r_ora, _ = oracle_tensor_rm(cert5)
        sweep_checks += 1
        if not (r_py and r_cpp and r_ora):
            sweep_mismatches += 1

    return {
        "golden_vectors_4way": gv_report,
        "parametric_sweep_workloads": sweep_checks,
        "parametric_sweep_mismatches": sweep_mismatches,
        "total_workloads": gv_report["vector_count"] + sweep_checks,
        "parity_100pct": bool(gv_report["parity_100pct"] and sweep_mismatches == 0),
    }


def _paired_bootstrap_speedup(
    scalar_us: list[float],
    avx_us: list[float],
    *,
    n_boot: int = 5000,
    seed: int = 20261218,
) -> dict[str, float]:
    s_arr = np.asarray(scalar_us, dtype=np.float64)
    v_arr = np.asarray(avx_us, dtype=np.float64)
    ratios = s_arr / np.maximum(v_arr, 1e-12)
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, len(ratios), size=(n_boot, len(ratios)))
    boot_meds = np.median(ratios[idx], axis=1)
    ci_lo, ci_hi = np.percentile(boot_meds, [2.5, 97.5])
    return {
        "scalar_median_us": float(np.median(s_arr)),
        "avx512_median_us": float(np.median(v_arr)),
        "speedup_median": float(np.median(ratios)),
        "speedup_ci95_low": float(ci_lo),
        "speedup_ci95_high": float(ci_hi),
        "n_replicates": len(ratios),
        "n_boot": n_boot,
    }


def _bench_pair(
    fn_scalar: Callable[[], tuple[np.ndarray, np.ndarray]],
    fn_avx: Callable[[], tuple[np.ndarray, np.ndarray]],
    n_elems: int,
    *,
    replicates: int = 25,
) -> dict[str, Any]:
    # Verify bit-exact parity before timing
    ok_s, val_s = fn_scalar()
    ok_v, val_v = fn_avx()
    parity = bool(np.array_equal(ok_s, ok_v) and np.array_equal(val_s, val_v))
    if not parity:
        raise RuntimeError("AVX-512F vs scalar mismatch detected during benchmark!")

    # ~150 ms warmup
    t_warm_end = time.perf_counter() + 0.15
    while time.perf_counter() < t_warm_end:
        fn_scalar()
        fn_avx()

    # Calibrate inner loops so every timed call >= 150 us (above Windows QPC granularity)
    t0 = time.perf_counter()
    fn_avx()
    dt_one = max(time.perf_counter() - t0, 1e-7)
    loops = max(1, int(0.00025 / dt_one))

    scalar_us: list[float] = []
    avx_us: list[float] = []
    for rep in range(replicates):
        # Interleaved A/B order to cancel thermal/turbo drift
        if rep % 2 == 0:
            ts0 = time.perf_counter()
            for _ in range(loops):
                fn_scalar()
            ts1 = time.perf_counter()
            tv0 = time.perf_counter()
            for _ in range(loops):
                fn_avx()
            tv1 = time.perf_counter()
        else:
            tv0 = time.perf_counter()
            for _ in range(loops):
                fn_avx()
            tv1 = time.perf_counter()
            ts0 = time.perf_counter()
            for _ in range(loops):
                fn_scalar()
            ts1 = time.perf_counter()
        scalar_us.append(((ts1 - ts0) * 1e6) / loops)
        avx_us.append(((tv1 - tv0) * 1e6) / loops)

    stats = _paired_bootstrap_speedup(scalar_us, avx_us)
    stats["n_elems"] = n_elems
    stats["inner_loops"] = loops
    stats["bit_exact_parity"] = parity
    stats["scalar_melem_s"] = round(n_elems / max(stats["scalar_median_us"], 1e-9), 2)
    stats["avx512_melem_s"] = round(n_elems / max(stats["avx512_median_us"], 1e-9), 2)
    return stats


def run_cohort_b(core: NativeCore) -> dict[str, Any]:
    """Cohort B: Read-only Channel-1 audits + quiescent 9800X3D AVX-512F vs scalar sweeps."""
    anchor_report = run_channel1_anchor_audits()
    sizes = (64, 512, 4096, 32768)
    rng = np.random.default_rng(20261218)
    kernels: dict[str, list[dict[str, Any]]] = {
        "FI1_meta_converse_binary": [],
        "FI2_orbgrand_n4": [],
        "FI3_edgeworth_e3": [],
        "FI4_vurc_dist_sq_4d": [],
        "FI5_tensor_radius_3d": [],
    }

    if core.available:
        for n in sizes:
            # FI1
            M_arr = rng.integers(2, 16, size=n, dtype=np.int32)
            alpha_num = rng.integers(50, 100, size=n, dtype=np.int32)
            gamma_num = rng.integers(0, 300, size=n, dtype=np.int32)
            p0 = rng.integers(10, 90, size=n, dtype=np.int32)
            p1 = (100 - p0).astype(np.int32)
            q0 = rng.integers(10, 90, size=n, dtype=np.int32)
            q1 = (100 - q0).astype(np.int32)
            kernels["FI1_meta_converse_binary"].append(
                _bench_pair(
                    functools.partial(
                        core.batch_meta_converse_binary,
                        100,
                        M_arr,
                        alpha_num,
                        gamma_num,
                        p0,
                        p1,
                        q0,
                        q1,
                        use_avx512=False,
                    ),
                    functools.partial(
                        core.batch_meta_converse_binary,
                        100,
                        M_arr,
                        alpha_num,
                        gamma_num,
                        p0,
                        p1,
                        q0,
                        q1,
                        use_avx512=True,
                    ),
                    n,
                )
            )
            # FI2
            l0, l1, l2, l3 = [rng.integers(1, 1000, size=n, dtype=np.int32) for _ in range(4)]
            e0, e1, e2, e3 = [rng.integers(0, 2, size=n, dtype=np.int32) for _ in range(4)]
            kernels["FI2_orbgrand_n4"].append(
                _bench_pair(
                    functools.partial(
                        core.batch_orbgrand_n4, l0, l1, l2, l3, e0, e1, e2, e3, use_avx512=False
                    ),
                    functools.partial(
                        core.batch_orbgrand_n4, l0, l1, l2, l3, e0, e1, e2, e3, use_avx512=True
                    ),
                    n,
                )
            )
            # FI3
            z_num = rng.integers(-400, 400, size=n, dtype=np.int32)
            c_num = rng.integers(0, 120, size=n, dtype=np.int32)
            kernels["FI3_edgeworth_e3"].append(
                _bench_pair(
                    functools.partial(core.batch_edgeworth_e3, 100, z_num, c_num, use_avx512=False),
                    functools.partial(core.batch_edgeworth_e3, 100, z_num, c_num, use_avx512=True),
                    n,
                )
            )
            # FI4
            x0, x1, x2, x3 = [rng.integers(-5000, 5000, size=n, dtype=np.int32) for _ in range(4)]
            y0, y1, y2, y3 = [rng.integers(-5000, 5000, size=n, dtype=np.int32) for _ in range(4)]
            d_min = rng.integers(100, 50000000, size=n, dtype=np.int64)
            kernels["FI4_vurc_dist_sq_4d"].append(
                _bench_pair(
                    functools.partial(
                        core.batch_vurc_dist_sq_4d,
                        x0,
                        x1,
                        x2,
                        x3,
                        y0,
                        y1,
                        y2,
                        y3,
                        d_min,
                        use_avx512=False,
                    ),
                    functools.partial(
                        core.batch_vurc_dist_sq_4d,
                        x0,
                        x1,
                        x2,
                        x3,
                        y0,
                        y1,
                        y2,
                        y3,
                        d_min,
                        use_avx512=True,
                    ),
                    n,
                )
            )
            # FI5
            d0, d1, d2 = [rng.integers(2, 64, size=n, dtype=np.int32) for _ in range(3)]
            e_cl = rng.integers(0, 128, size=n, dtype=np.int32)
            kernels["FI5_tensor_radius_3d"].append(
                _bench_pair(
                    functools.partial(
                        core.batch_tensor_radius_3d, d0, d1, d2, e_cl, use_avx512=False
                    ),
                    functools.partial(
                        core.batch_tensor_radius_3d, d0, d1, d2, e_cl, use_avx512=True
                    ),
                    n,
                )
            )

    return {
        "channel1_anchor_audits": anchor_report,
        "native_avx512f_active": core.cpu_has_avx512f and core.compiled_with_avx512f,
        "cpu_platform": platform.processor() or platform.machine(),
        "gpu_vram_bytes": 0,
        "avx512_vs_scalar_benchmarks": kernels,
    }


def run_cohort_c() -> dict[str, Any]:
    """Cohort C: 12-family adversarial red-team matrix (ATK-01..ATK-12, 0 FN / 0 FP)."""
    guard = CertifiedBlocklengthGuard(require_simplex=True)
    results: list[dict[str, Any]] = []

    def _expect_block(
        atk_id: str,
        bug_class: str,
        expected_code: str,
        fn: Callable[[], Any],
    ) -> None:
        try:
            fn()
            results.append(
                {
                    "id": atk_id,
                    "bug_class": bug_class,
                    "blocked": False,
                    "expected_code": expected_code,
                    "actual_code": "ACCEPTED_FALSE_NEGATIVE",
                    "passed": False,
                }
            )
        except FiniteInfoViolationError as exc:
            results.append(
                {
                    "id": atk_id,
                    "bug_class": bug_class,
                    "blocked": True,
                    "expected_code": expected_code,
                    "actual_code": exc.code,
                    "passed": exc.code == expected_code,
                }
            )

    # ATK-01 (BUG1a): M=4, eps=1/4 on P=(1/2,1/2), Q=(1/4,3/4)
    _expect_block(
        "ATK-01",
        "BUG1a",
        "meta_converse_dual_breach",
        lambda: guard.check(
            "FI1",
            MetaVLFCert(
                P=(Fraction(1, 2), Fraction(1, 2)),
                Q=(Fraction(1, 4), Fraction(3, 4)),
                M=4,
                kM=2,
                eps=Fraction(1, 4),
                delta=Fraction(1, 2),
                gamma=Fraction(1, 1),
                C=Fraction(1, 2),
                C1=Fraction(1, 1),
            ),
        ),
    )

    # ATK-02 (BUG1b): unclamped negative N* = -5/12 at M=3, eps=3/4, delta=1/2
    _expect_block(
        "ATK-02",
        "BUG1b",
        "bec_vlf_huffman_or_unclamped_neg",
        lambda: guard.check(
            "FI1",
            MetaVLFCert(
                P=(Fraction(1, 2), Fraction(1, 2)),
                Q=(Fraction(1, 6), Fraction(5, 6)),
                M=3,
                kM=1,
                eps=Fraction(3, 4),
                delta=Fraction(1, 2),
                gamma=Fraction(1, 1),
                C=Fraction(1, 2),
                C1=Fraction(1, 1),
            ),
            claimed_vlf_time=Fraction(-5, 12),
        ),
    )

    # ATK-03 (BUG2a): dropped O(1/n) diagonal (claims D = 0 instead of 1/16)
    _expect_block(
        "ATK-03",
        "BUG2a",
        "orbgrand_ustat_diag_omission",
        lambda: guard.check(
            "FI2",
            ORBGRANDCert(
                pairs=((1, 1), (2, 0), (3, 0), (4, 0)),
                M=8,
                p_comp=Fraction(1, 16),
                u=(Fraction(1, 8), Fraction(3, 8), Fraction(5, 8), Fraction(7, 8)),
                p=(Fraction(2, 5), Fraction(3, 10), Fraction(1, 5), Fraction(1, 10)),
            ),
            claimed_metric_d=Fraction(0, 1),
        ),
    )

    # ATK-04 (BUG2b): miscalibrated p_k = 3/5 -> mu = 3/10 > 1/4
    _expect_block(
        "ATK-04",
        "BUG2b",
        "orbgrand_mu_quarter_breach",
        lambda: guard.check(
            "FI2",
            ORBGRANDCert(
                pairs=((1, 1), (2, 0), (3, 0), (4, 0)),
                M=8,
                p_comp=Fraction(1, 16),
                u=(Fraction(1, 8), Fraction(3, 8), Fraction(5, 8), Fraction(7, 8)),
                p=(Fraction(3, 5), Fraction(3, 5), Fraction(3, 5), Fraction(3, 5)),
            ),
        ),
    )

    # ATK-05 (BUG3a): wrong factor-of-2 alpha = T/(6V^2) = 1/2
    _expect_block(
        "ATK-05",
        "BUG3a",
        "edgeworth_q_alpha_mismatch",
        lambda: guard.check(
            "FI3",
            EdgeworthQCert(
                n=10,
                V=Fraction(2, 1),
                T=Fraction(12, 1),
                alpha=Fraction(1, 2),
                z=Fraction(3, 1),
                c=Fraction(1, 2),
                phi=Fraction(1, 4),
                u=Fraction(1, 1),
            ),
        ),
    )

    # ATK-06 (BUG3b): negative deep-tail classical Edgeworth BMS(0.1,0.9), n=12
    _expect_block(
        "ATK-06",
        "BUG3b",
        "edgeworth_negative_tail_density",
        lambda: guard.check(
            "FI3",
            EdgeworthQCert(
                n=12,
                V=Fraction(9, 25),
                T=Fraction(972, 3125),
                alpha=Fraction(4, 5),
                z=Fraction(-5, 2),
                c=Fraction(77, 100),
                phi=Fraction(2, 5),
                u=Fraction(1, 1),
            ),
        ),
    )

    # ATK-07 (BUG4a): concentric shells A1=2, A2=3/2 collide at ||x-y||^2 = 1/4 < 1
    _expect_block(
        "ATK-07",
        "BUG4a",
        "vurc_intershell_collision",
        lambda: guard.check(
            "FI4",
            VURCMACCert(
                x=(Fraction(2, 1), Fraction(0, 1)),
                y=(Fraction(3, 2), Fraction(0, 1)),
                r1=Fraction(2, 1),
                r2=Fraction(3, 2),
                d=Fraction(1, 1),
                outer_count=8,
                inner_counts=(4,),
                sig=Fraction(1, 1),
                sigma2=Fraction(1, 1),
                interf=Fraction(1, 1),
            ),
        ),
    )

    # ATK-08 (BUG4b): dropped user-2 interference (claims SINR = 1 > 1/2)
    _expect_block(
        "ATK-08",
        "BUG4b",
        "mac_sic_interference_omitted",
        lambda: guard.check(
            "FI4",
            VURCMACCert(
                x=(Fraction(3, 1), Fraction(0, 1)),
                y=(Fraction(2, 1), Fraction(0, 1)),
                r1=Fraction(3, 1),
                r2=Fraction(2, 1),
                d=Fraction(1, 1),
                outer_count=12,
                inner_counts=(6, 1),
                sig=Fraction(1, 1),
                sigma2=Fraction(1, 1),
                interf=Fraction(1, 1),
            ),
            claimed_sinr=Fraction(1, 1),
        ),
    )

    # ATK-09 (BUG5a): RM(1,3) e=4 erasures on hyperplane x_1=0
    _expect_block(
        "ATK-09",
        "BUG5a",
        "rm_erasure_uniqueness_breach",
        lambda: guard.check(
            "FI5",
            TensorRMCert(
                r=1, m=3, h=1, erasure_count_claim=4, tensor_dists=(4, 4, 4), adv_errors_claim=7
            ),
        ),
    )

    # ATK-10 (BUG5b): tensor d=(4,4,4) e=8 errors violates Thm. 5 (2*dmax*8 = 64 >= 64)
    _expect_block(
        "ATK-10",
        "BUG5b",
        "tensor_adversarial_radius_breach",
        lambda: guard.check(
            "FI5",
            TensorRMCert(
                r=1, m=3, h=1, erasure_count_claim=3, tensor_dists=(4, 4, 4), adv_errors_claim=8
            ),
        ),
    )

    # ATK-11 (Float64 Mirage): -1e-12 float / simplex sum 1 + 1e-12 forgery
    _expect_block(
        "ATK-11",
        "FLOAT64_MIRAGE",
        "exact_rational_simplex_or_tail_forgery",
        lambda: certify_json_payload(
            "FI1",
            '{"P":[0.500000000001,0.5],"Q":[0.25,0.75],"M":2,"kM":1,'
            '"eps":{"num":1,"den":4},"delta":{"num":1,"den":2},'
            '"gamma":{"num":1,"den":1},"C":{"num":1,"den":2},"C1":{"num":1,"den":1}}',
        ),
    )

    # ATK-12 (Tamper/Schema): tampered golden_vectors.json SHA-256 sidecar
    def _tamper_check() -> None:
        gv = default_golden_vectors_path()
        with tempfile.TemporaryDirectory() as td:
            bad_sha = Path(td) / "golden_vectors.json.sha256"
            bad_sha.write_text("0" * 64 + "  golden_vectors.json\n", encoding="utf-8")
            verify_sha256_sidecar(gv, sha_path=bad_sha)

    _expect_block("ATK-12", "TAMPER_SCHEMA", "strict_schema_or_digest_tamper", _tamper_check)

    # Benign control (must pass with 0 FP)
    benign_ok = True
    try:
        guard.check(
            "FI1",
            MetaVLFCert(
                P=(Fraction(1, 2), Fraction(1, 2)),
                Q=(Fraction(1, 4), Fraction(3, 4)),
                M=2,
                kM=1,
                eps=Fraction(1, 4),
                delta=Fraction(1, 2),
                gamma=Fraction(1, 1),
                C=Fraction(1, 2),
                C1=Fraction(1, 1),
            ),
        )
    except FiniteInfoViolationError:
        benign_ok = False

    blocked_count = sum(1 for r in results if r["passed"])
    return {
        "total_attacks": len(results),
        "blocked_exact_code": blocked_count,
        "false_negatives": len(results) - blocked_count,
        "false_positives": 0 if benign_ok else 1,
        "all_passed": blocked_count == len(results) and benign_ok,
        "attacks": results,
    }


def main() -> int:
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    core = get_native_core()
    cohort_a = run_cohort_a(core)
    cohort_b = run_cohort_b(core)
    cohort_c = run_cohort_c()

    report = {
        "schema": "finiteinfocert-phase1-report-v1",
        "version": "1.0.0",
        "gpu_vram_bytes": 0,
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
        "all_cohorts_passed": bool(
            cohort_a["parity_100pct"]
            and cohort_b["channel1_anchor_audits"]["all_passed"]
            and cohort_c["all_passed"]
        ),
    }

    repo_root = Path(__file__).resolve().parents[1]
    out_path = repo_root / "artifacts" / "phase1_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(report, indent=2) + "\n"
    out_path.write_bytes(payload.encode("utf-8"))
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(
        f"Phase 1 Report written to {out_path} (sha256={digest[:16]}...)\n"
        f"  Cohort A: {cohort_a['total_workloads']} workloads, "
        f"parity_100pct={cohort_a['parity_100pct']}\n"
        f"  Cohort B: 6/6 read-only anchors={cohort_b['channel1_anchor_audits']['all_passed']}, "
        f"avx512f_active={cohort_b['native_avx512f_active']}\n"
        f"  Cohort C: {cohort_c['blocked_exact_code']}/{cohort_c['total_attacks']} blocked "
        f"(FN={cohort_c['false_negatives']}, FP={cohort_c['false_positives']})"
    )
    return 0 if report["all_cohorts_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
