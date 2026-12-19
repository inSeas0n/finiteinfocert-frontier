"""Standalone Pure-Init Lean 4.37.0 certificate witness emitter."""

from __future__ import annotations

from fractions import Fraction

from .ir import EdgeworthQCert, MetaVLFCert, ORBGRANDCert, TensorRMCert, VURCMACCert


def _lean_rat(q: Fraction) -> str:
    return f"⟨{q.numerator}, {q.denominator}, by decide⟩"


def _lean_rat_list(xs: tuple[Fraction, ...]) -> str:
    return "[" + ", ".join(_lean_rat(x) for x in xs) + "]"


def emit_meta_vlf_lean(cert: MetaVLFCert, theorem_name: str = "cert_meta_vlf_ok") -> str:
    return (
        "import FiniteInfoCert\n\n"
        "open FiniteInfoCert FiniteInfoCert.MetaVLF\n\n"
        f"def {theorem_name}_cert : MetaVLFCert :=\n"
        "  {\n"
        f"    P := {_lean_rat_list(cert.P)}\n"
        f"    Q := {_lean_rat_list(cert.Q)}\n"
        f"    M := {cert.M}\n"
        f"    kM := {cert.kM}\n"
        f"    eps := {_lean_rat(cert.eps)}\n"
        f"    delta := {_lean_rat(cert.delta)}\n"
        f"    gamma := {_lean_rat(cert.gamma)}\n"
        f"    C := {_lean_rat(cert.C)}\n"
        f"    C1 := {_lean_rat(cert.C1)}\n"
        "  }\n\n"
        f"theorem {theorem_name} : verifyMetaVLF {theorem_name}_cert = true := rfl\n"
    )


def emit_orbgrand_lean(cert: ORBGRANDCert, theorem_name: str = "cert_orbgrand_ok") -> str:
    pairs_str = "[" + ", ".join(f"({lam}, {err})" for lam, err in cert.pairs) + "]"
    return (
        "import FiniteInfoCert\n\n"
        "open FiniteInfoCert FiniteInfoCert.ORBGRAND\n\n"
        f"def {theorem_name}_cert : ORBGRANDCert :=\n"
        "  {\n"
        f"    pairs := {pairs_str}\n"
        f"    M := {cert.M}\n"
        f"    pComp := {_lean_rat(cert.p_comp)}\n"
        f"    u := {_lean_rat_list(cert.u)}\n"
        f"    p := {_lean_rat_list(cert.p)}\n"
        "  }\n\n"
        f"theorem {theorem_name} : verifyORBGRAND {theorem_name}_cert = true := rfl\n"
    )


def emit_edgeworth_q_lean(cert: EdgeworthQCert, theorem_name: str = "cert_edgeworth_ok") -> str:
    return (
        "import FiniteInfoCert\n\n"
        "open FiniteInfoCert FiniteInfoCert.EdgeworthQ\n\n"
        f"def {theorem_name}_cert : EdgeworthQCert :=\n"
        "  {\n"
        f"    n := {cert.n}\n"
        f"    V := {_lean_rat(cert.V)}\n"
        f"    T := {_lean_rat(cert.T)}\n"
        f"    alpha := {_lean_rat(cert.alpha)}\n"
        f"    z := {_lean_rat(cert.z)}\n"
        f"    c := {_lean_rat(cert.c)}\n"
        f"    phi := {_lean_rat(cert.phi)}\n"
        f"    u := {_lean_rat(cert.u)}\n"
        "  }\n\n"
        f"theorem {theorem_name} : verifyEdgeworthQ {theorem_name}_cert = true := rfl\n"
    )


def emit_vurc_mac_lean(cert: VURCMACCert, theorem_name: str = "cert_vurc_mac_ok") -> str:
    inners = "[" + ", ".join(str(c) for c in cert.inner_counts) + "]"
    return (
        "import FiniteInfoCert\n\n"
        "open FiniteInfoCert FiniteInfoCert.VURCMAC\n\n"
        f"def {theorem_name}_cert : VURCMACCert :=\n"
        "  {\n"
        f"    x := {_lean_rat_list(cert.x)}\n"
        f"    y := {_lean_rat_list(cert.y)}\n"
        f"    r1 := {_lean_rat(cert.r1)}\n"
        f"    r2 := {_lean_rat(cert.r2)}\n"
        f"    d := {_lean_rat(cert.d)}\n"
        f"    outerCount := {cert.outer_count}\n"
        f"    innerCounts := {inners}\n"
        f"    sig := {_lean_rat(cert.sig)}\n"
        f"    sigma2 := {_lean_rat(cert.sigma2)}\n"
        f"    interf := {_lean_rat(cert.interf)}\n"
        "  }\n\n"
        f"theorem {theorem_name} : verifyVURCMAC {theorem_name}_cert = true := rfl\n"
    )


def emit_tensor_rm_lean(cert: TensorRMCert, theorem_name: str = "cert_tensor_rm_ok") -> str:
    ds_str = "[" + ", ".join(str(d) for d in cert.tensor_dists) + "]"
    return (
        "import FiniteInfoCert\n\n"
        "open FiniteInfoCert FiniteInfoCert.TensorRM\n\n"
        f"def {theorem_name}_cert : TensorRMCert :=\n"
        "  {\n"
        f"    r := {cert.r}\n"
        f"    m := {cert.m}\n"
        f"    h := {cert.h}\n"
        f"    erasureCountClaim := {cert.erasure_count_claim}\n"
        f"    tensorDists := {ds_str}\n"
        f"    advErrorsClaim := {cert.adv_errors_claim}\n"
        "  }\n\n"
        f"theorem {theorem_name} : verifyTensorRM {theorem_name}_cert = true := rfl\n"
    )
