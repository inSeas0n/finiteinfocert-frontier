"""ctypes ABI bridge to native C++20/AVX-512F finiteinfo_core DLL/SO."""

from __future__ import annotations

import ctypes
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

from .edgeworth_q import verify_edgeworth_q
from .ir import (
    CertResult,
    EdgeworthQCert,
    MetaVLFCert,
    ORBGRANDCert,
    TensorRMCert,
    VURCMACCert,
)
from .meta_vlf import verify_meta_vlf
from .orbgrand import verify_orbgrand
from .tensor_rm import verify_tensor_rm
from .vurc_mac import verify_vurc_mac

_I32P = ctypes.POINTER(ctypes.c_int32)
_I64P = ctypes.POINTER(ctypes.c_int64)
_U8P = ctypes.POINTER(ctypes.c_uint8)
_I64_MIN = -(1 << 63) + 1
_I64_MAX = (1 << 63) - 1


def _default_lib_path() -> Path:
    repo_root = Path(__file__).resolve().parents[2]
    if sys.platform == "win32":
        return repo_root / "artifacts" / "finiteinfo_core.dll"
    if sys.platform == "darwin":
        return repo_root / "artifacts" / "libfiniteinfo_core.dylib"
    return repo_root / "artifacts" / "libfiniteinfo_core.so"


def _fits_i64(v: int) -> bool:
    return _I64_MIN <= v <= _I64_MAX


def _frac_pair_fits(q: Fraction) -> bool:
    return _fits_i64(q.numerator) and _fits_i64(q.denominator)


class NativeCore:
    """Thin ctypes wrapper with fail-closed `-2` overflow fallback to exact `Fraction`."""

    def __init__(self, lib_path: Path | None = None) -> None:
        self.lib_path = lib_path or _default_lib_path()
        self._lib: ctypes.CDLL | None = None
        if self.lib_path.exists():
            lib = ctypes.CDLL(str(self.lib_path))
            self._bind_signatures(lib)
            self._lib = lib

    @property
    def available(self) -> bool:
        return self._lib is not None

    @property
    def abi_version(self) -> int:
        if self._lib is None:
            return 0
        return int(self._lib.fic_abi_version())

    @property
    def cpu_has_avx512f(self) -> bool:
        if self._lib is None:
            return False
        return bool(self._lib.fic_cpu_has_avx512f())

    @property
    def compiled_with_avx512f(self) -> bool:
        if self._lib is None:
            return False
        return bool(self._lib.fic_compiled_with_avx512f())

    @staticmethod
    def _bind_signatures(lib: ctypes.CDLL) -> None:
        lib.fic_abi_version.argtypes = []
        lib.fic_abi_version.restype = ctypes.c_int32
        lib.fic_cpu_has_avx512f.argtypes = []
        lib.fic_cpu_has_avx512f.restype = ctypes.c_int32
        lib.fic_compiled_with_avx512f.argtypes = []
        lib.fic_compiled_with_avx512f.restype = ctypes.c_int32

        lib.fic_verify_meta_vlf.argtypes = [
            ctypes.c_int32,
            _I64P,
            _I64P,
            _I64P,
            _I64P,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            _I64P,
            _I64P,
            _I64P,
            _I64P,
        ]
        lib.fic_verify_meta_vlf.restype = ctypes.c_int32

        lib.fic_verify_orbgrand.argtypes = [
            ctypes.c_int32,
            _I64P,
            _I64P,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int32,
            _I64P,
            _I64P,
            _I64P,
            _I64P,
            _I64P,
            _I64P,
            _I64P,
            _I64P,
        ]
        lib.fic_verify_orbgrand.restype = ctypes.c_int32

        lib.fic_verify_edgeworth_q.argtypes = [
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            _I64P,
            _I64P,
        ]
        lib.fic_verify_edgeworth_q.restype = ctypes.c_int32

        lib.fic_verify_vurc_mac.argtypes = [
            ctypes.c_int32,
            _I64P,
            _I64P,
            _I64P,
            _I64P,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int32,
            _I64P,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            _I64P,
            _I64P,
        ]
        lib.fic_verify_vurc_mac.restype = ctypes.c_int32

        lib.fic_verify_tensor_rm.argtypes = [
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.c_int32,
            _I64P,
            ctypes.c_int64,
            _I64P,
            _I64P,
            _I64P,
        ]
        lib.fic_verify_tensor_rm.restype = ctypes.c_int32

        for fn_name in (
            "fic_batch_meta_converse_binary_scalar",
            "fic_batch_meta_converse_binary_avx512",
        ):
            fn = getattr(lib, fn_name)
            fn.argtypes = [
                ctypes.c_int32,
                ctypes.c_int32,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _U8P,
                _I64P,
            ]
            fn.restype = ctypes.c_int32

        for fn_name in ("fic_batch_orbgrand_n4_scalar", "fic_batch_orbgrand_n4_avx512"):
            fn = getattr(lib, fn_name)
            fn.argtypes = [
                ctypes.c_int32,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _U8P,
                _I64P,
            ]
            fn.restype = ctypes.c_int32

        for fn_name in ("fic_batch_edgeworth_e3_scalar", "fic_batch_edgeworth_e3_avx512"):
            fn = getattr(lib, fn_name)
            fn.argtypes = [ctypes.c_int32, ctypes.c_int32, _I32P, _I32P, _U8P, _I64P]
            fn.restype = ctypes.c_int32

        for fn_name in (
            "fic_batch_vurc_dist_sq_4d_scalar",
            "fic_batch_vurc_dist_sq_4d_avx512",
        ):
            fn = getattr(lib, fn_name)
            fn.argtypes = [
                ctypes.c_int32,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I32P,
                _I64P,
                _U8P,
                _I64P,
            ]
            fn.restype = ctypes.c_int32

        for fn_name in (
            "fic_batch_tensor_radius_3d_scalar",
            "fic_batch_tensor_radius_3d_avx512",
        ):
            fn = getattr(lib, fn_name)
            fn.argtypes = [ctypes.c_int32, _I32P, _I32P, _I32P, _I32P, _U8P, _I64P]
            fn.restype = ctypes.c_int32

    def verify_meta_vlf(self, cert: MetaVLFCert) -> tuple[bool, dict[str, Any]]:
        if self._lib is None or len(cert.P) != len(cert.Q) or len(cert.P) == 0:
            res: CertResult = verify_meta_vlf(cert)
            return res.accepted, {"backend": "python_fallback", "outputs": res.outputs}
        all_fracs = (
            *cert.P,
            *cert.Q,
            cert.eps,
            cert.delta,
            cert.gamma,
            cert.C,
            cert.C1,
        )
        if not all(_frac_pair_fits(f) for f in all_fracs) or not (
            _fits_i64(cert.M) and _fits_i64(cert.kM)
        ):
            res = verify_meta_vlf(cert)
            return res.accepted, {"backend": "python_overflow_fallback", "outputs": res.outputs}
        m_len = len(cert.P)
        p_num = (ctypes.c_int64 * m_len)(*[f.numerator for f in cert.P])
        p_den = (ctypes.c_int64 * m_len)(*[f.denominator for f in cert.P])
        q_num = (ctypes.c_int64 * m_len)(*[f.numerator for f in cert.Q])
        q_den = (ctypes.c_int64 * m_len)(*[f.denominator for f in cert.Q])
        b_n, b_d = ctypes.c_int64(0), ctypes.c_int64(1)
        ns_n, ns_d = ctypes.c_int64(0), ctypes.c_int64(1)
        rc = int(
            self._lib.fic_verify_meta_vlf(
                m_len,
                p_num,
                p_den,
                q_num,
                q_den,
                cert.M,
                cert.kM,
                cert.eps.numerator,
                cert.eps.denominator,
                cert.delta.numerator,
                cert.delta.denominator,
                cert.gamma.numerator,
                cert.gamma.denominator,
                cert.C.numerator,
                cert.C.denominator,
                cert.C1.numerator,
                cert.C1.denominator,
                ctypes.byref(b_n),
                ctypes.byref(b_d),
                ctypes.byref(ns_n),
                ctypes.byref(ns_d),
            )
        )
        if rc == -2:
            res = verify_meta_vlf(cert)
            return res.accepted, {"backend": "python_overflow_fallback", "outputs": res.outputs}
        return rc == 1, {
            "backend": "native_cpp20",
            "rc": rc,
            "beta_dual": {"num": int(b_n.value), "den": int(b_d.value)},
            "vlf_optimal_time": {"num": int(ns_n.value), "den": int(ns_d.value)},
        }

    def verify_orbgrand(self, cert: ORBGRANDCert) -> tuple[bool, dict[str, Any]]:
        if self._lib is None or len(cert.pairs) == 0 or len(cert.u) != len(cert.p):
            res = verify_orbgrand(cert)
            return res.accepted, {"backend": "python_fallback", "outputs": res.outputs}
        n_pairs = len(cert.pairs)
        m_quant = len(cert.u)
        if m_quant == 0:
            res = verify_orbgrand(cert)
            return res.accepted, {"backend": "python_fallback", "outputs": res.outputs}
        lambdas = (ctypes.c_int64 * n_pairs)(*[p[0] for p in cert.pairs])
        errs = (ctypes.c_int64 * n_pairs)(*[p[1] for p in cert.pairs])
        u_num = (ctypes.c_int64 * m_quant)(*[f.numerator for f in cert.u])
        u_den = (ctypes.c_int64 * m_quant)(*[f.denominator for f in cert.u])
        p_num = (ctypes.c_int64 * m_quant)(*[f.numerator for f in cert.p])
        p_den = (ctypes.c_int64 * m_quant)(*[f.denominator for f in cert.p])
        d_n, d_d = ctypes.c_int64(0), ctypes.c_int64(1)
        mu_n, mu_d = ctypes.c_int64(0), ctypes.c_int64(1)
        rc = int(
            self._lib.fic_verify_orbgrand(
                n_pairs,
                lambdas,
                errs,
                cert.M,
                cert.p_comp.numerator,
                cert.p_comp.denominator,
                m_quant,
                u_num,
                u_den,
                p_num,
                p_den,
                ctypes.byref(d_n),
                ctypes.byref(d_d),
                ctypes.byref(mu_n),
                ctypes.byref(mu_d),
            )
        )
        if rc == -2:
            res = verify_orbgrand(cert)
            return res.accepted, {"backend": "python_overflow_fallback", "outputs": res.outputs}
        return rc == 1, {
            "backend": "native_cpp20",
            "rc": rc,
            "metric_d": {"num": int(d_n.value), "den": int(d_d.value)},
            "metric_mu": {"num": int(mu_n.value), "den": int(mu_d.value)},
        }

    def verify_edgeworth_q(self, cert: EdgeworthQCert) -> tuple[bool, dict[str, Any]]:
        if self._lib is None:
            res = verify_edgeworth_q(cert)
            return res.accepted, {"backend": "python_fallback", "outputs": res.outputs}
        e3_n, e3_d = ctypes.c_int64(0), ctypes.c_int64(1)
        rc = int(
            self._lib.fic_verify_edgeworth_q(
                cert.n,
                cert.V.numerator,
                cert.V.denominator,
                cert.T.numerator,
                cert.T.denominator,
                cert.alpha.numerator,
                cert.alpha.denominator,
                cert.z.numerator,
                cert.z.denominator,
                cert.c.numerator,
                cert.c.denominator,
                cert.phi.numerator,
                cert.phi.denominator,
                cert.u.numerator,
                cert.u.denominator,
                ctypes.byref(e3_n),
                ctypes.byref(e3_d),
            )
        )
        if rc == -2:
            res = verify_edgeworth_q(cert)
            return res.accepted, {"backend": "python_overflow_fallback", "outputs": res.outputs}
        return rc == 1, {
            "backend": "native_cpp20",
            "rc": rc,
            "edgeworth_e3": {"num": int(e3_n.value), "den": int(e3_d.value)},
        }

    def verify_vurc_mac(self, cert: VURCMACCert) -> tuple[bool, dict[str, Any]]:
        if self._lib is None or len(cert.x) == 0 or len(cert.x) != len(cert.y):
            res = verify_vurc_mac(cert)
            return res.accepted, {"backend": "python_fallback", "outputs": res.outputs}
        dim = len(cert.x)
        x_num = (ctypes.c_int64 * dim)(*[f.numerator for f in cert.x])
        x_den = (ctypes.c_int64 * dim)(*[f.denominator for f in cert.x])
        y_num = (ctypes.c_int64 * dim)(*[f.numerator for f in cert.y])
        y_den = (ctypes.c_int64 * dim)(*[f.denominator for f in cert.y])
        n_inner = len(cert.inner_counts)
        inner_arr = (ctypes.c_int64 * max(1, n_inner))(*cert.inner_counts) if n_inner > 0 else None
        ds_n, ds_d = ctypes.c_int64(0), ctypes.c_int64(1)
        rc = int(
            self._lib.fic_verify_vurc_mac(
                dim,
                x_num,
                x_den,
                y_num,
                y_den,
                cert.r1.numerator,
                cert.r1.denominator,
                cert.r2.numerator,
                cert.r2.denominator,
                cert.d.numerator,
                cert.d.denominator,
                cert.outer_count,
                n_inner,
                inner_arr,
                cert.sig.numerator,
                cert.sig.denominator,
                cert.sigma2.numerator,
                cert.sigma2.denominator,
                cert.interf.numerator,
                cert.interf.denominator,
                ctypes.byref(ds_n),
                ctypes.byref(ds_d),
            )
        )
        if rc == -2:
            res = verify_vurc_mac(cert)
            return res.accepted, {"backend": "python_overflow_fallback", "outputs": res.outputs}
        return rc == 1, {
            "backend": "native_cpp20",
            "rc": rc,
            "dist_sq": {"num": int(ds_n.value), "den": int(ds_d.value)},
        }

    def verify_tensor_rm(self, cert: TensorRMCert) -> tuple[bool, dict[str, Any]]:
        if self._lib is None or len(cert.tensor_dists) == 0:
            res = verify_tensor_rm(cert)
            return res.accepted, {"backend": "python_fallback", "outputs": res.outputs}
        t_len = len(cert.tensor_dists)
        ds_arr = (ctypes.c_int64 * t_len)(*cert.tensor_dists)
        out_rm, out_td, out_tau = ctypes.c_int64(0), ctypes.c_int64(0), ctypes.c_int64(0)
        rc = int(
            self._lib.fic_verify_tensor_rm(
                cert.r,
                cert.m,
                cert.h,
                cert.erasure_count_claim,
                t_len,
                ds_arr,
                cert.adv_errors_claim,
                ctypes.byref(out_rm),
                ctypes.byref(out_td),
                ctypes.byref(out_tau),
            )
        )
        if rc == -2:
            res = verify_tensor_rm(cert)
            return res.accepted, {"backend": "python_overflow_fallback", "outputs": res.outputs}
        return rc == 1, {
            "backend": "native_cpp20",
            "rc": rc,
            "rm_dist": int(out_rm.value),
            "tensor_dist": int(out_td.value),
            "tensor_adv_radius": int(out_tau.value),
        }

    # --- Batched 8-wide AVX-512F vs scalar kernels ---

    def batch_meta_converse_binary(
        self,
        common_den: int,
        M_arr: np.ndarray,
        alpha_num: np.ndarray,
        gamma_num: np.ndarray,
        p0_num: np.ndarray,
        p1_num: np.ndarray,
        q0_num: np.ndarray,
        q1_num: np.ndarray,
        *,
        use_avx512: bool = True,
    ) -> tuple[np.ndarray, np.ndarray]:
        if self._lib is None:
            raise RuntimeError("Native library not loaded")
        n = int(M_arr.shape[0])
        out_ok = np.empty(n, dtype=np.uint8)
        out_beta = np.empty(n, dtype=np.int64)
        fn = (
            self._lib.fic_batch_meta_converse_binary_avx512
            if use_avx512
            else self._lib.fic_batch_meta_converse_binary_scalar
        )
        rc = int(
            fn(
                n,
                int(common_den),
                M_arr.ctypes.data_as(_I32P),
                alpha_num.ctypes.data_as(_I32P),
                gamma_num.ctypes.data_as(_I32P),
                p0_num.ctypes.data_as(_I32P),
                p1_num.ctypes.data_as(_I32P),
                q0_num.ctypes.data_as(_I32P),
                q1_num.ctypes.data_as(_I32P),
                out_ok.ctypes.data_as(_U8P),
                out_beta.ctypes.data_as(_I64P),
            )
        )
        if rc != 0:
            raise RuntimeError(f"fic_batch_meta_converse_binary failed with rc={rc}")
        return out_ok, out_beta

    def batch_orbgrand_n4(
        self,
        l0: np.ndarray,
        l1: np.ndarray,
        l2: np.ndarray,
        l3: np.ndarray,
        e0: np.ndarray,
        e1: np.ndarray,
        e2: np.ndarray,
        e3: np.ndarray,
        *,
        use_avx512: bool = True,
    ) -> tuple[np.ndarray, np.ndarray]:
        if self._lib is None:
            raise RuntimeError("Native library not loaded")
        n = int(l0.shape[0])
        out_ok = np.empty(n, dtype=np.uint8)
        out_w = np.empty(n, dtype=np.int64)
        fn = (
            self._lib.fic_batch_orbgrand_n4_avx512
            if use_avx512
            else self._lib.fic_batch_orbgrand_n4_scalar
        )
        rc = int(
            fn(
                n,
                l0.ctypes.data_as(_I32P),
                l1.ctypes.data_as(_I32P),
                l2.ctypes.data_as(_I32P),
                l3.ctypes.data_as(_I32P),
                e0.ctypes.data_as(_I32P),
                e1.ctypes.data_as(_I32P),
                e2.ctypes.data_as(_I32P),
                e3.ctypes.data_as(_I32P),
                out_ok.ctypes.data_as(_U8P),
                out_w.ctypes.data_as(_I64P),
            )
        )
        if rc != 0:
            raise RuntimeError(f"fic_batch_orbgrand_n4 failed with rc={rc}")
        return out_ok, out_w

    def batch_edgeworth_e3(
        self,
        common_den: int,
        z_num: np.ndarray,
        c_num: np.ndarray,
        *,
        use_avx512: bool = True,
    ) -> tuple[np.ndarray, np.ndarray]:
        if self._lib is None:
            raise RuntimeError("Native library not loaded")
        n = int(z_num.shape[0])
        out_ok = np.empty(n, dtype=np.uint8)
        out_e3 = np.empty(n, dtype=np.int64)
        fn = (
            self._lib.fic_batch_edgeworth_e3_avx512
            if use_avx512
            else self._lib.fic_batch_edgeworth_e3_scalar
        )
        rc = int(
            fn(
                n,
                int(common_den),
                z_num.ctypes.data_as(_I32P),
                c_num.ctypes.data_as(_I32P),
                out_ok.ctypes.data_as(_U8P),
                out_e3.ctypes.data_as(_I64P),
            )
        )
        if rc != 0:
            raise RuntimeError(f"fic_batch_edgeworth_e3 failed with rc={rc}")
        return out_ok, out_e3

    def batch_vurc_dist_sq_4d(
        self,
        x0: np.ndarray,
        x1: np.ndarray,
        x2: np.ndarray,
        x3: np.ndarray,
        y0: np.ndarray,
        y1: np.ndarray,
        y2: np.ndarray,
        y3: np.ndarray,
        d_sq_min: np.ndarray,
        *,
        use_avx512: bool = True,
    ) -> tuple[np.ndarray, np.ndarray]:
        if self._lib is None:
            raise RuntimeError("Native library not loaded")
        n = int(x0.shape[0])
        out_ok = np.empty(n, dtype=np.uint8)
        out_dsq = np.empty(n, dtype=np.int64)
        fn = (
            self._lib.fic_batch_vurc_dist_sq_4d_avx512
            if use_avx512
            else self._lib.fic_batch_vurc_dist_sq_4d_scalar
        )
        rc = int(
            fn(
                n,
                x0.ctypes.data_as(_I32P),
                x1.ctypes.data_as(_I32P),
                x2.ctypes.data_as(_I32P),
                x3.ctypes.data_as(_I32P),
                y0.ctypes.data_as(_I32P),
                y1.ctypes.data_as(_I32P),
                y2.ctypes.data_as(_I32P),
                y3.ctypes.data_as(_I32P),
                d_sq_min.ctypes.data_as(_I64P),
                out_ok.ctypes.data_as(_U8P),
                out_dsq.ctypes.data_as(_I64P),
            )
        )
        if rc != 0:
            raise RuntimeError(f"fic_batch_vurc_dist_sq_4d failed with rc={rc}")
        return out_ok, out_dsq

    def batch_tensor_radius_3d(
        self,
        d0: np.ndarray,
        d1: np.ndarray,
        d2: np.ndarray,
        e_claim: np.ndarray,
        *,
        use_avx512: bool = True,
    ) -> tuple[np.ndarray, np.ndarray]:
        if self._lib is None:
            raise RuntimeError("Native library not loaded")
        n = int(d0.shape[0])
        out_ok = np.empty(n, dtype=np.uint8)
        out_tau = np.empty(n, dtype=np.int64)
        fn = (
            self._lib.fic_batch_tensor_radius_3d_avx512
            if use_avx512
            else self._lib.fic_batch_tensor_radius_3d_scalar
        )
        rc = int(
            fn(
                n,
                d0.ctypes.data_as(_I32P),
                d1.ctypes.data_as(_I32P),
                d2.ctypes.data_as(_I32P),
                e_claim.ctypes.data_as(_I32P),
                out_ok.ctypes.data_as(_U8P),
                out_tau.ctypes.data_as(_I64P),
            )
        )
        if rc != 0:
            raise RuntimeError(f"fic_batch_tensor_radius_3d failed with rc={rc}")
        return out_ok, out_tau


_DEFAULT_CORE: NativeCore | None = None


def get_native_core() -> NativeCore:
    global _DEFAULT_CORE
    if _DEFAULT_CORE is None:
        _DEFAULT_CORE = NativeCore()
    return _DEFAULT_CORE
