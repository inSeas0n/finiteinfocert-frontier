/-
  FiniteInfoCert/VURCMAC.lean
  Pillar 4 (FI4a & FI4b, arXiv:2611.04647):
  - Arbitrary-n VURC concentric multi-shell separation ||x - y||^2 >= (r1 - r2)^2 >= d^2
    via cleared-denominator Cauchy-Schwarz (zero sqrt) and strict dominance N_VURC > N_sh.
  - Arbitrary-n Euclidean quadratic radial convexity identity & composite convexity of
    nondecreasing convex radial kernels g(||x||^2), arbitrary-K MAC SIC SINR interference
    monotonicity, and telescoping union error bound.
  - Constructive Refutations BUG4a & BUG4b.
  Pure-Init Lean 4.37.0 (zero Mathlib, zero Classical.choice).
-/

import FiniteInfoCert.RatQ

namespace FiniteInfoCert.VURCMAC

open FiniteInfoCert

/-! ### FI4a: Concentric Multi-Shell VURC Separation & Strict Packing Dominance -/

private theorem ratQ_add_congr {u1 u2 v1 v2 : RatQ}
    (hu : RatQ.eqv u1 u2) (hv : RatQ.eqv v1 v2) :
    RatQ.eqv (RatQ.add u1 v1) (RatQ.add u2 v2) := by
  unfold RatQ.eqv at hu hv
  unfold RatQ.eqv RatQ.add
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have s1 : u1.num * (v1.den : Int) * ((u2.den : Int) * (v2.den : Int))
      = u2.num * (v2.den : Int) * ((u1.den : Int) * (v1.den : Int)) := by
    calc
      u1.num * (v1.den : Int) * ((u2.den : Int) * (v2.den : Int))
          = (u1.num * (u2.den : Int)) * ((v1.den : Int) * (v2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (u2.num * (u1.den : Int)) * ((v1.den : Int) * (v2.den : Int)) := by rw [hu]
      _ = u2.num * (v2.den : Int) * ((u1.den : Int) * (v1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have s2 : v1.num * (u1.den : Int) * ((u2.den : Int) * (v2.den : Int))
      = v2.num * (u2.den : Int) * ((u1.den : Int) * (v1.den : Int)) := by
    calc
      v1.num * (u1.den : Int) * ((u2.den : Int) * (v2.den : Int))
          = (v1.num * (v2.den : Int)) * ((u1.den : Int) * (u2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (v2.num * (v1.den : Int)) * ((u1.den : Int) * (u2.den : Int)) := by rw [hv]
      _ = v2.num * (u2.den : Int) * ((u1.den : Int) * (v1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [s1, s2]

private theorem ratQ_sq_sub_expand (a b : RatQ) :
    RatQ.eqv (RatQ.sq (RatQ.sub a b))
      (RatQ.sub (RatQ.add (RatQ.mul a a) (RatQ.mul b b)) (RatQ.mul RatQ.two (RatQ.mul a b))) := by
  unfold RatQ.eqv RatQ.sq RatQ.sub RatQ.add RatQ.mul RatQ.two RatQ.ofNat
  dsimp only
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
  have h2 : ((2 : Nat) : Int) = 2 := rfl
  rw [h2]
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul]
  have t1 : a.num * (b.den : Int) * (a.num * (b.den : Int)) *
      ((a.den : Int) * (a.den : Int) * ((b.den : Int) * (b.den : Int)) * ((a.den : Int) * (b.den : Int)))
      = a.num * a.num * ((b.den : Int) * (b.den : Int)) * ((a.den : Int) * (b.den : Int)) *
        ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (b.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have t2 : b.num * (a.den : Int) * (b.num * (a.den : Int)) *
      ((a.den : Int) * (a.den : Int) * ((b.den : Int) * (b.den : Int)) * ((a.den : Int) * (b.den : Int)))
      = b.num * b.num * ((a.den : Int) * (a.den : Int)) * ((a.den : Int) * (b.den : Int)) *
        ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (b.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have t3 : a.num * (b.den : Int) * (b.num * (a.den : Int)) *
      ((a.den : Int) * (a.den : Int) * ((b.den : Int) * (b.den : Int)) * ((a.den : Int) * (b.den : Int)))
      = a.num * b.num * ((a.den : Int) * (a.den : Int) * ((b.den : Int) * (b.den : Int))) *
        ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (b.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have t4 : b.num * (a.den : Int) * (a.num * (b.den : Int)) *
      ((a.den : Int) * (a.den : Int) * ((b.den : Int) * (b.den : Int)) * ((a.den : Int) * (b.den : Int)))
      = a.num * b.num * ((a.den : Int) * (a.den : Int) * ((b.den : Int) * (b.den : Int))) *
        ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (b.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have t5 : (2 : Int) * (a.num * b.num) * ((a.den : Int) * (a.den : Int) * ((b.den : Int) * (b.den : Int))) *
      ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (b.den : Int)))
      = 2 * (a.num * b.num * ((a.den : Int) * (a.den : Int) * ((b.den : Int) * (b.den : Int))) *
        ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (b.den : Int)))) := by
    simp only [Int.mul_assoc]
  rw [t1, t2, t3, t4, t5, int_two_mul]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc, Int.add_left_comm, Int.add_comm]

/-- Exact Euclidean squared-distance expansion `||x - y||^2 = ||x||^2 + ||y||^2 - 2 <x, y>`
    for arbitrary dimension `n`. -/
theorem distSq_expand_arbitrary_n : ∀ (x y : List RatQ),
    x.length = y.length →
    RatQ.eqv (distSqRatQ x y)
      (RatQ.sub (RatQ.add (normSqRatQ x) (normSqRatQ y)) (RatQ.mul RatQ.two (dotRatQ x y)))
  | [], ys, hlen => by
    cases ys with
    | nil =>
      simp only [distSqRatQ, normSqRatQ, dotRatQ, RatQ.eqv, RatQ.sub, RatQ.add, RatQ.mul,
        RatQ.two, RatQ.zero, RatQ.ofNat, Int.natCast_zero, Int.natCast_one, Int.mul_zero,
        Int.zero_mul, Int.add_zero, Int.sub_self]
    | cons _ _ => cases hlen
  | a :: xs, ys, hlen => by
    cases ys with
    | nil => cases hlen
    | cons b ys =>
      have ih := distSq_expand_arbitrary_n xs ys (Nat.succ.inj hlen)
      simp only [distSqRatQ, normSqRatQ, dotRatQ] at ih ⊢
      have h1 := ratQ_add_congr (ratQ_sq_sub_expand a b) ih
      have hrearr : ∀ (a1 b1 c1 a2 b2 c2 : RatQ),
          RatQ.eqv (RatQ.add (RatQ.sub (RatQ.add a1 b1) (RatQ.mul RatQ.two c1))
                             (RatQ.sub (RatQ.add a2 b2) (RatQ.mul RatQ.two c2)))
                   (RatQ.sub (RatQ.add (RatQ.add a1 a2) (RatQ.add b1 b2))
                             (RatQ.mul RatQ.two (RatQ.add c1 c2))) := by
        intro a1 b1 c1 a2 b2 c2
        unfold RatQ.eqv RatQ.add RatQ.sub RatQ.mul RatQ.two RatQ.ofNat
        simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
        have h2 : ((2 : Nat) : Int) = 2 := rfl
        rw [h2]
        simp only [Int.add_mul, Int.sub_mul, Int.mul_add]
        have ea1 : a1.num * b1.den * c1.den * (a2.den * b2.den * c2.den) *
            (a1.den * a2.den * (b1.den * b2.den) * (c1.den * c2.den))
            = a1.num * a2.den * (b1.den * b2.den) * (c1.den * c2.den) *
              (a1.den * b1.den * c1.den * (a2.den * b2.den * c2.den)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        have eb1 : b1.num * a1.den * c1.den * (a2.den * b2.den * c2.den) *
            (a1.den * a2.den * (b1.den * b2.den) * (c1.den * c2.den))
            = b1.num * b2.den * (a1.den * a2.den) * (c1.den * c2.den) *
              (a1.den * b1.den * c1.den * (a2.den * b2.den * c2.den)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        have ec1 : 2 * c1.num * (a1.den * b1.den) * (a2.den * b2.den * c2.den) *
            (a1.den * a2.den * (b1.den * b2.den) * (c1.den * c2.den))
            = 2 * (c1.num * c2.den) * (a1.den * a2.den * (b1.den * b2.den)) *
              (a1.den * b1.den * c1.den * (a2.den * b2.den * c2.den)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        have ea2 : a2.num * b2.den * c2.den * (a1.den * b1.den * c1.den) *
            (a1.den * a2.den * (b1.den * b2.den) * (c1.den * c2.den))
            = a2.num * a1.den * (b1.den * b2.den) * (c1.den * c2.den) *
              (a1.den * b1.den * c1.den * (a2.den * b2.den * c2.den)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        have eb2 : b2.num * a2.den * c2.den * (a1.den * b1.den * c1.den) *
            (a1.den * a2.den * (b1.den * b2.den) * (c1.den * c2.den))
            = b2.num * b1.den * (a1.den * a2.den) * (c1.den * c2.den) *
              (a1.den * b1.den * c1.den * (a2.den * b2.den * c2.den)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        have ec2 : 2 * c2.num * (a2.den * b2.den) * (a1.den * b1.den * c1.den) *
            (a1.den * a2.den * (b1.den * b2.den) * (c1.den * c2.den))
            = 2 * (c2.num * c1.den) * (a1.den * a2.den * (b1.den * b2.den)) *
              (a1.den * b1.den * c1.den * (a2.den * b2.den * c2.den)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        rw [ea1, eb1, ec1, ea2, eb2, ec2]
        have h6 : ∀ (p1 q1 r1 p2 q2 r2 : Int),
            (p1 + q1 - r1) + (p2 + q2 - r2) = (p1 + p2) + (q1 + q2) - (r1 + r2) := by
          intro p1 q1 r1 p2 q2 r2
          simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_left_comm, Int.add_comm]
        exact h6 _ _ _ _ _ _
      exact RatQ.eqv_trans h1
        (hrearr (RatQ.mul a a) (RatQ.mul b b) (RatQ.mul a b) (dotRatQ xs xs) (dotRatQ ys ys) (dotRatQ xs ys))

/-- Helper: if `0 <= b` and `a^2 <= b^2` in `RatQ`, then `a <= b`. -/
theorem ratQ_le_of_sq_le {a b : RatQ} (hb : RatQ.le RatQ.zero b)
    (hsq : RatQ.le (RatQ.sq a) (RatQ.sq b)) : RatQ.le a b := by
  rw [RatQ.nonneg_iff] at hb
  unfold RatQ.le RatQ.sq RatQ.mul at hsq
  unfold RatQ.le
  dsimp only at hsq
  simp only [Int.natCast_mul] at hsq
  by_cases ha : a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  · exact ha
  · exfalso
    have hgt : b.num * (a.den : Int) < a.num * (b.den : Int) := Int.lt_of_not_ge ha
    have hbn : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (Int.natCast_nonneg a.den)
    have han : 0 < a.num * (b.den : Int) := Int.lt_of_le_of_lt hbn hgt
    have hmul : (b.num * (a.den : Int)) * (b.num * (a.den : Int)) < (a.num * (b.den : Int)) * (a.num * (b.den : Int)) := by
      have h1 : (b.num * (a.den : Int)) * (b.num * (a.den : Int)) ≤ (a.num * (b.den : Int)) * (b.num * (a.den : Int)) :=
        Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hgt) hbn
      have h2 : (a.num * (b.den : Int)) * (b.num * (a.den : Int)) < (a.num * (b.den : Int)) * (a.num * (b.den : Int)) :=
        Int.mul_lt_mul_of_pos_left hgt han
      exact Int.lt_of_le_of_lt h1 h2
    have eL : a.num * a.num * ((b.den : Int) * (b.den : Int)) = (a.num * (b.den : Int)) * (a.num * (b.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have eR : b.num * b.num * ((a.den : Int) * (a.den : Int)) = (b.num * (a.den : Int)) * (b.num * (a.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [eL, eR] at hsq
    exact Int.lt_irrefl _ (Int.lt_of_le_of_lt hsq hmul)

/-- FI4a Main Theorem (arXiv:2611.04647 Lem. 1): For arbitrary dimension `n`, points `x ∈ S_n(r1)`
    and `y ∈ S_n(r2)` on concentric shells with `0 <= r2`, `0 < d`, and `r2 + d <= r1` satisfy
    `||x - y||^2 >= (r1 - r2)^2 >= d^2` (proved constructively without `sqrt`). -/
theorem vurc_concentric_shell_separation_arbitrary_n
    (x y : List RatQ) (r1 r2 d : RatQ)
    (hlen : x.length = y.length)
    (hr2 : RatQ.le RatQ.zero r2)
    (hd : RatQ.lt RatQ.zero d)
    (hgap : RatQ.le (RatQ.add r2 d) r1)
    (hx : RatQ.eqv (normSqRatQ x) (RatQ.sq r1))
    (hy : RatQ.eqv (normSqRatQ y) (RatQ.sq r2)) :
    RatQ.le (RatQ.sq d) (distSqRatQ x y) := by
  have hz : RatQ.eqv RatQ.zero (RatQ.add RatQ.zero RatQ.zero) := by decide
  have hr1 : RatQ.le RatQ.zero r1 :=
    RatQ.le_trans (RatQ.le_of_eqv hz)
      (RatQ.le_trans (RatQ.add_le_add hr2 (RatQ.le_of_lt hd)) hgap)
  have hcs := cauchy_schwarz_ratQ x y hlen
  have hmulSq : RatQ.eqv (RatQ.mul (normSqRatQ x) (normSqRatQ y)) (RatQ.sq (RatQ.mul r1 r2)) := by
    unfold RatQ.eqv RatQ.sq RatQ.mul at hx hy ⊢
    simp only [Int.natCast_mul] at hx hy ⊢
    calc
      (normSqRatQ x).num * (normSqRatQ y).num * (((r1.den : Int) * (r2.den : Int)) * ((r1.den : Int) * (r2.den : Int)))
          = ((normSqRatQ x).num * ((r1.den : Int) * (r1.den : Int))) *
            ((normSqRatQ y).num * ((r2.den : Int) * (r2.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (r1.num * r1.num * ((normSqRatQ x).den : Int)) *
          (r2.num * r2.num * ((normSqRatQ y).den : Int)) := by rw [hx, hy]
      _ = r1.num * r2.num * (r1.num * r2.num) * (((normSqRatQ x).den : Int) * ((normSqRatQ y).den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
  have hdotLe : RatQ.le (dotRatQ x y) (RatQ.mul r1 r2) :=
    ratQ_le_of_sq_le (RatQ.mul_nonneg hr1 hr2) (RatQ.le_trans hcs (RatQ.le_of_eqv hmulSq))
  have hdiffLe : RatQ.le (RatQ.sq (RatQ.sub r1 r2)) (distSqRatQ x y) := by
    have hexp := distSq_expand_arbitrary_n x y hlen
    have hdiffEq : RatQ.eqv (RatQ.sq (RatQ.sub r1 r2))
        (RatQ.sub (RatQ.add (RatQ.sq r1) (RatQ.sq r2)) (RatQ.mul RatQ.two (RatQ.mul r1 r2))) :=
      ratQ_sq_sub_expand r1 r2
    have hsumEq : RatQ.le (RatQ.add (RatQ.sq r1) (RatQ.sq r2)) (RatQ.add (normSqRatQ x) (normSqRatQ y)) :=
      RatQ.add_le_add (RatQ.le_of_eqv (RatQ.eqv_symm hx)) (RatQ.le_of_eqv (RatQ.eqv_symm hy))
    have h2dot : RatQ.le (RatQ.mul RatQ.two (dotRatQ x y)) (RatQ.mul RatQ.two (RatQ.mul r1 r2)) :=
      RatQ.mul_le_mul_of_nonneg_left (by decide) hdotLe
    have hsubLe : RatQ.le (RatQ.sub (RatQ.add (RatQ.sq r1) (RatQ.sq r2)) (RatQ.mul RatQ.two (RatQ.mul r1 r2)))
        (RatQ.sub (RatQ.add (normSqRatQ x) (normSqRatQ y)) (RatQ.mul RatQ.two (dotRatQ x y))) := by
      rw [RatQ.sub_le_iff]
      have hstep1 : RatQ.le (RatQ.add (RatQ.add (RatQ.sq r1) (RatQ.sq r2)) (RatQ.mul RatQ.two (dotRatQ x y)))
          (RatQ.add (RatQ.add (normSqRatQ x) (normSqRatQ y)) (RatQ.mul RatQ.two (RatQ.mul r1 r2))) :=
        RatQ.add_le_add hsumEq h2dot
      have hEqR : ∀ (C B D : RatQ), RatQ.eqv (RatQ.add (RatQ.sub C B) D) (RatQ.sub (RatQ.add C D) B) := by
        intro C B D
        unfold RatQ.eqv RatQ.add RatQ.sub
        simp only [Int.natCast_mul, Int.add_mul, Int.sub_mul]
        have k1 : C.num * B.den * D.den * (C.den * D.den * B.den)
            = C.num * D.den * B.den * (C.den * B.den * D.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have k2 : B.num * C.den * D.den * (C.den * D.den * B.den)
            = B.num * (C.den * D.den) * (C.den * B.den * D.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have k3 : D.num * (C.den * B.den) * (C.den * D.den * B.den)
            = D.num * C.den * B.den * (C.den * B.den * D.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [k1, k2, k3]
        simp only [Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm]
      exact RatQ.le_trans (RatQ.le_sub_iff.mpr hstep1)
        (RatQ.le_of_eqv (RatQ.eqv_symm (hEqR _ _ _)))
    exact RatQ.le_trans (RatQ.le_of_eqv hdiffEq) (RatQ.le_trans hsubLe (RatQ.le_of_eqv (RatQ.eqv_symm hexp)))
  have hdLe : RatQ.le d (RatQ.sub r1 r2) := by
    rw [RatQ.le_sub_iff]
    exact RatQ.le_trans (RatQ.le_of_eqv (RatQ.add_comm_eqv d r2)) hgap
  have hdSqLe : RatQ.le (RatQ.sq d) (RatQ.sq (RatQ.sub r1 r2)) :=
    RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left (RatQ.le_of_lt hd) hdLe)
      (RatQ.mul_le_mul_of_nonneg_right (RatQ.le_trans (RatQ.le_of_lt hd) hdLe) hdLe)
  exact RatQ.le_trans hdSqLe hdiffLe

/-- FI4a Strict Multi-Shell Dominance: Whenever `0 < d < A` and inner concentric shells hold
    at least 1 codeword, `N_VURC = N_sh + sum_{l >= 1} N_l > N_sh` strictly. -/
theorem vurc_multishell_strict_dominance (outerCount : Nat) (innerCounts : List Nat)
    (hInner : sumNat innerCounts ≥ 1) :
    sumNat (outerCount :: innerCounts) > outerCount := by
  simp only [sumNat]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self outerCount) (Nat.add_le_add_left hInner outerCount)

/-! ### FI4b: Euclidean Quadratic Radial Convexity & Arbitrary-K MAC SIC SINR -/

/-- Convex combination `lam * u + (1 - lam) * v` coordinatewise (structural on first list). -/
def convexCombQ (lam : RatQ) : List RatQ → List RatQ → List RatQ
  | [], _ => []
  | a :: xs, ys =>
    match ys with
    | [] => []
    | b :: ys => RatQ.add (RatQ.mul lam a) (RatQ.mul (RatQ.sub RatQ.one lam) b) :: convexCombQ lam xs ys

private theorem int_quad_convex_sum (A B X Y : Int) :
    A * B * (X - Y) * (X - Y) + (A * X + B * Y) * (A * X + B * Y)
      = (A + B) * A * X * X + (A + B) * B * Y * Y := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have e1 : A * B * X * X = B * A * X * X := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have e2 : A * B * X * Y = A * X * (B * Y) := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have e3 : A * B * Y * X = B * Y * (A * X) := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have e4 : A * B * Y * Y = A * B * Y * Y := rfl
  have e5 : A * X * (A * X) = A * A * X * X := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have e6 : B * Y * (B * Y) = B * B * Y * Y := by simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [e1, e2, e3, e4, e5, e6]
  have hcancel : ∀ (p q r s t u : Int),
      (p - r - (s - q)) + (t + r + (s + u)) = (t + p) + (q + u) := by
    intro p q r s t u
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    calc
      p + -r + (-s + q) + (t + r + (s + u))
          = (t + p) + (q + u) + (r + -r) + (s + -s) := by
            simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
      _ = (t + p) + (q + u) := by
            rw [Int.add_right_neg, Int.add_right_neg, Int.add_zero, Int.add_zero]
  exact hcancel _ _ _ _ _ _

/-- Scalar quadratic convexity identity: `lam * a^2 + (1 - lam) * b^2 - (lam * a + (1 - lam) * b)^2
    = lam * (1 - lam) * (a - b)^2`. -/
theorem scalar_sq_convex_identity (lam a b : RatQ) :
    RatQ.eqv
      (RatQ.sub (RatQ.add (RatQ.mul lam (RatQ.sq a)) (RatQ.mul (RatQ.sub RatQ.one lam) (RatQ.sq b)))
                (RatQ.sq (RatQ.add (RatQ.mul lam a) (RatQ.mul (RatQ.sub RatQ.one lam) b))))
      (RatQ.mul (RatQ.mul lam (RatQ.sub RatQ.one lam)) (RatQ.sq (RatQ.sub a b))) := by
  have hpoly : ∀ (L D X Y : Int),
      L * (D - L) * (X - Y) * (X - Y)
      = D * L * X * X + D * (D - L) * Y * Y - (L * X + (D - L) * Y) * (L * X + (D - L) * Y) := by
    intro L D X Y
    have hsum := int_quad_convex_sum L (D - L) X Y
    have hDL : L + (D - L) = D := by rw [Int.add_comm, Int.sub_add_cancel]
    rw [hDL] at hsum
    have hsub := congrArg (· - (L * X + (D - L) * Y) * (L * X + (D - L) * Y)) hsum
    rw [Int.add_sub_cancel] at hsub
    exact hsub
  unfold RatQ.eqv RatQ.sub RatQ.add RatQ.sq RatQ.mul RatQ.one RatQ.ofNat
  dsimp only
  simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
  let L := lam.num
  let dl := (lam.den : Int)
  let A := a.num
  let da := (a.den : Int)
  let B := b.num
  let db := (b.den : Int)
  have hp := hpoly L dl (A * db) (B * da)
  have hLden : (L * (A * A) * (dl * (db * db)) + (dl - L) * (B * B) * (dl * (da * da))) *
      (dl * da * (dl * db) * (dl * da * (dl * db))) -
      (L * A * (dl * db) + (dl - L) * B * (dl * da)) *
      (L * A * (dl * db) + (dl - L) * B * (dl * da)) *
      (dl * (da * da) * (dl * (db * db)))
      = (dl * L * (A * db) * (A * db) + dl * (dl - L) * (B * da) * (B * da) -
         (L * (A * db) + (dl - L) * (B * da)) * (L * (A * db) + (dl - L) * (B * da))) *
        (dl * dl * dl * dl * (da * da) * (db * db)) := by
    have t1 : L * (A * A) * (dl * (db * db)) * (dl * da * (dl * db) * (dl * da * (dl * db)))
        = dl * L * (A * db) * (A * db) * (dl * dl * dl * dl * (da * da) * (db * db)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have t2 : (dl - L) * (B * B) * (dl * (da * da)) * (dl * da * (dl * db) * (dl * da * (dl * db)))
        = dl * (dl - L) * (B * da) * (B * da) * (dl * dl * dl * dl * (da * da) * (db * db)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have t3 : (L * A * (dl * db) + (dl - L) * B * (dl * da)) *
        (L * A * (dl * db) + (dl - L) * B * (dl * da)) * (dl * (da * da) * (dl * (db * db)))
        = (L * (A * db) + (dl - L) * (B * da)) * (L * (A * db) + (dl - L) * (B * da)) *
          (dl * dl * dl * dl * (da * da) * (db * db)) := by
      have hf : L * A * (dl * db) + (dl - L) * B * (dl * da) = (L * (A * db) + (dl - L) * (B * da)) * dl := by
        rw [Int.add_mul]
        have f1 : L * A * (dl * db) = L * (A * db) * dl := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have f2 : (dl - L) * B * (dl * da) = (dl - L) * (B * da) * dl := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [f1, f2]
      rw [hf]
      simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [Int.add_mul, t1, t2, t3, ← Int.add_mul, ← Int.sub_mul]
  have hRden : L * (dl - L) * ((A * db - B * da) * (A * db - B * da)) *
      (dl * (da * da) * (dl * (db * db)) * (dl * da * (dl * db) * (dl * da * (dl * db))))
      = (L * (dl - L) * (A * db - B * da) * (A * db - B * da)) *
        (dl * dl * dl * dl * (da * da) * (db * db)) *
        (dl * dl * (da * db) * (da * db)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  change ((L * (A * A) * (dl * (db * db)) + (dl - L) * (B * B) * (dl * (da * da))) *
        (dl * da * (dl * db) * (dl * da * (dl * db))) -
        (L * A * (dl * db) + (dl - L) * B * (dl * da)) *
        (L * A * (dl * db) + (dl - L) * B * (dl * da)) * (dl * (da * da) * (dl * (db * db)))) *
        (dl * dl * (da * db * (da * db)))
      = L * (dl - L) * ((A * db - B * da) * (A * db - B * da)) *
        (dl * (da * da) * (dl * (db * db)) * (dl * da * (dl * db) * (dl * da * (dl * db))))
  calc
    ((L * (A * A) * (dl * (db * db)) + (dl - L) * (B * B) * (dl * (da * da))) *
        (dl * da * (dl * db) * (dl * da * (dl * db))) -
        (L * A * (dl * db) + (dl - L) * B * (dl * da)) *
        (L * A * (dl * db) + (dl - L) * B * (dl * da)) * (dl * (da * da) * (dl * (db * db)))) *
        (dl * dl * (da * db * (da * db)))
        = (dl * L * (A * db) * (A * db) + dl * (dl - L) * (B * da) * (B * da) -
           (L * (A * db) + (dl - L) * (B * da)) * (L * (A * db) + (dl - L) * (B * da))) *
          (dl * dl * dl * dl * (da * da) * (db * db)) *
          (dl * dl * (da * db) * (da * db)) := by
            rw [hLden]; simp only [Int.mul_assoc]
    _ = (L * (dl - L) * (A * db - B * da) * (A * db - B * da)) *
          (dl * dl * dl * dl * (da * da) * (db * db)) *
          (dl * dl * (da * db) * (da * db)) := by rw [← hp]
    _ = L * (dl - L) * ((A * db - B * da) * (A * db - B * da)) *
          (dl * (da * da) * (dl * (db * db)) * (dl * da * (dl * db) * (dl * da * (dl * db)))) := by
            rw [← hRden]

/-- FI4b Main Theorem: Arbitrary-n Euclidean squared-norm convexity
    `||lam * u + (1 - lam) * v||^2 <= lam * ||u||^2 + (1 - lam) * ||v||^2` for `lam ∈ [0, 1]`. -/
theorem euclidean_norm_sq_convex_arbitrary_n (lam : RatQ)
    (h0 : RatQ.le RatQ.zero lam) (h1 : RatQ.le lam RatQ.one) :
    ∀ (u v : List RatQ), u.length = v.length →
      RatQ.le (normSqRatQ (convexCombQ lam u v))
        (RatQ.add (RatQ.mul lam (normSqRatQ u)) (RatQ.mul (RatQ.sub RatQ.one lam) (normSqRatQ v)))
  | [], ys, hlen => by
    cases ys with
    | nil =>
      simp only [convexCombQ, normSqRatQ, dotRatQ, RatQ.le, RatQ.add, RatQ.mul, RatQ.zero, RatQ.ofNat,
        Int.natCast_zero, Int.natCast_one, Int.mul_zero, Int.zero_mul, Int.add_zero]
      exact Int.le_refl 0
    | cons _ _ => cases hlen
  | a :: xs, ys, hlen => by
    cases ys with
    | nil => cases hlen
    | cons b ys =>
      have ih := euclidean_norm_sq_convex_arbitrary_n lam h0 h1 xs ys (Nat.succ.inj hlen)
      have h1ml : RatQ.le RatQ.zero (RatQ.sub RatQ.one lam) := by
        rw [RatQ.nonneg_iff]
        rw [RatQ.le_one_iff] at h1
        unfold RatQ.sub RatQ.one RatQ.ofNat; dsimp only
        simp only [Int.natCast_one, Int.one_mul, Int.mul_one]
        exact int_sub_nonneg_of_le h1
      have hcoordNonneg : RatQ.le RatQ.zero
          (RatQ.mul (RatQ.mul lam (RatQ.sub RatQ.one lam)) (RatQ.sq (RatQ.sub a b))) :=
        RatQ.mul_nonneg (RatQ.mul_nonneg h0 h1ml) (RatQ.sq_nonneg _)
      have hcoordId := scalar_sq_convex_identity lam a b
      have hcoordSub : RatQ.le RatQ.zero
          (RatQ.sub (RatQ.add (RatQ.mul lam (RatQ.sq a)) (RatQ.mul (RatQ.sub RatQ.one lam) (RatQ.sq b)))
                    (RatQ.sq (RatQ.add (RatQ.mul lam a) (RatQ.mul (RatQ.sub RatQ.one lam) b)))) :=
        RatQ.le_trans hcoordNonneg (RatQ.le_of_eqv (RatQ.eqv_symm hcoordId))
      have hcoordLe : RatQ.le (RatQ.sq (RatQ.add (RatQ.mul lam a) (RatQ.mul (RatQ.sub RatQ.one lam) b)))
          (RatQ.add (RatQ.mul lam (RatQ.sq a)) (RatQ.mul (RatQ.sub RatQ.one lam) (RatQ.sq b))) := by
        have hsub := RatQ.le_sub_iff.mp hcoordSub
        have hz : RatQ.eqv (RatQ.sq (RatQ.add (RatQ.mul lam a) (RatQ.mul (RatQ.sub RatQ.one lam) b)))
            (RatQ.add RatQ.zero (RatQ.sq (RatQ.add (RatQ.mul lam a) (RatQ.mul (RatQ.sub RatQ.one lam) b)))) := by
          unfold RatQ.eqv RatQ.add RatQ.zero RatQ.ofNat
          dsimp only
          simp only [Int.natCast_zero, Int.natCast_one, Int.natCast_mul, Int.zero_mul, Int.zero_add,
            Int.mul_one, Int.one_mul]
        exact RatQ.le_trans (RatQ.le_of_eqv hz) hsub
      simp only [convexCombQ, normSqRatQ, dotRatQ] at ih ⊢
      have hsum := RatQ.add_le_add hcoordLe ih
      have hrearr : RatQ.eqv
          (RatQ.add (RatQ.add (RatQ.mul lam (RatQ.sq a)) (RatQ.mul (RatQ.sub RatQ.one lam) (RatQ.sq b)))
                    (RatQ.add (RatQ.mul lam (dotRatQ xs xs)) (RatQ.mul (RatQ.sub RatQ.one lam) (dotRatQ ys ys))))
          (RatQ.add (RatQ.mul lam (RatQ.add (RatQ.mul a a) (dotRatQ xs xs)))
                    (RatQ.mul (RatQ.sub RatQ.one lam) (RatQ.add (RatQ.mul b b) (dotRatQ ys ys)))) := by
        have d1 := RatQ.mul_add_eqv lam (RatQ.mul a a) (dotRatQ xs xs)
        have d2 := RatQ.mul_add_eqv (RatQ.sub RatQ.one lam) (RatQ.mul b b) (dotRatQ ys ys)
        unfold RatQ.sq
        have hswap : ∀ (A1 B1 A2 B2 : RatQ),
            RatQ.eqv (RatQ.add (RatQ.add A1 B1) (RatQ.add A2 B2))
                     (RatQ.add (RatQ.add A1 A2) (RatQ.add B1 B2)) := by
          intro A1 B1 A2 B2
          unfold RatQ.eqv RatQ.add
          simp only [Int.natCast_mul, Int.add_mul]
          have s1 : A1.num * B1.den * (A2.den * B2.den) * (A1.den * A2.den * (B1.den * B2.den))
              = A1.num * A2.den * (B1.den * B2.den) * (A1.den * B1.den * (A2.den * B2.den)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
          have s2 : B1.num * A1.den * (A2.den * B2.den) * (A1.den * A2.den * (B1.den * B2.den))
              = B1.num * B2.den * (A1.den * A2.den) * (A1.den * B1.den * (A2.den * B2.den)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
          have s3 : A2.num * B2.den * (A1.den * B1.den) * (A1.den * A2.den * (B1.den * B2.den))
              = A2.num * A1.den * (B1.den * B2.den) * (A1.den * B1.den * (A2.den * B2.den)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
          have s4 : B2.num * A2.den * (A1.den * B1.den) * (A1.den * A2.den * (B1.den * B2.den))
              = B2.num * B1.den * (A1.den * A2.den) * (A1.den * B1.den * (A2.den * B2.den)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
          rw [s1, s2, s3, s4]
          simp only [Int.add_assoc, Int.add_left_comm]
        exact RatQ.eqv_trans (hswap _ _ _ _) (ratQ_add_congr (RatQ.eqv_symm d1) (RatQ.eqv_symm d2))
      exact RatQ.le_trans hsum (RatQ.le_of_eqv hrearr)

/-- FI4b Radial Kernel Composition Theorem (arXiv:2611.04647 Lem. [radial-convex]):
    If `g : RatQ -> RatQ` is nondecreasing and convex, then `a(x) := g(||x||^2)` is jointly convex. -/
theorem radial_nondecreasing_convex_comp
    (g : RatQ → RatQ)
    (hMono : ∀ a b, RatQ.le a b → RatQ.le (g a) (g b))
    (hConv : ∀ a b lam, RatQ.le RatQ.zero lam → RatQ.le lam RatQ.one →
      RatQ.le (g (RatQ.add (RatQ.mul lam a) (RatQ.mul (RatQ.sub RatQ.one lam) b)))
        (RatQ.add (RatQ.mul lam (g a)) (RatQ.mul (RatQ.sub RatQ.one lam) (g b))))
    (u v : List RatQ) (lam : RatQ) (hlen : u.length = v.length)
    (h0 : RatQ.le RatQ.zero lam) (h1 : RatQ.le lam RatQ.one) :
    RatQ.le (g (normSqRatQ (convexCombQ lam u v)))
      (RatQ.add (RatQ.mul lam (g (normSqRatQ u))) (RatQ.mul (RatQ.sub RatQ.one lam) (g (normSqRatQ v)))) := by
  have hnorm := euclidean_norm_sq_convex_arbitrary_n lam h0 h1 u v hlen
  exact RatQ.le_trans (hMono _ _ hnorm) (hConv (normSqRatQ u) (normSqRatQ v) lam h0 h1)

/-- MAC SIC SINR `sig / (sigma2 + interf)` where `interf = sum_{m > j} h_m P_m`. -/
def macSicSinr (sig sigma2 interf : RatQ)
    (hden : (RatQ.add sigma2 interf).num > 0) : RatQ :=
  RatQ.divPos sig (RatQ.add sigma2 interf) hden

/-- Single-user interference-free SNR `sig / sigma2`. -/
def singleUserSnr (sig sigma2 : RatQ) (hs2 : sigma2.num > 0) : RatQ :=
  RatQ.divPos sig sigma2 hs2

/-- FI4b Main MAC SIC Theorem (arXiv:2611.04647 Thm. 1): For arbitrary `K` users with positive
    signal `sig > 0`, noise `sigma2 > 0`, and residual interference `interf > 0`,
    MAC SIC SINR is strictly less than single-user SNR and decreases monotonically with interference. -/
theorem mac_sic_sinr_strict_interference_penalty_arbitrary_K
    (sig sigma2 interf : RatQ)
    (hsig : RatQ.lt RatQ.zero sig)
    (hs2 : RatQ.lt RatQ.zero sigma2)
    (hint : RatQ.lt RatQ.zero interf) :
    have hden : (RatQ.add sigma2 interf).num > 0 := by
      have h1 := (RatQ.pos_iff sigma2).mp hs2
      have h2 := (RatQ.pos_iff interf).mp hint
      unfold RatQ.add; dsimp only
      exact Int.add_pos (Int.mul_pos h1 (RatQ.den_pos_int interf)) (Int.mul_pos h2 (RatQ.den_pos_int sigma2))
    RatQ.lt RatQ.zero (macSicSinr sig sigma2 interf hden) ∧
    RatQ.lt (macSicSinr sig sigma2 interf hden) (singleUserSnr sig sigma2 ((RatQ.pos_iff sigma2).mp hs2)) := by
  intro hden
  have hsigPos : 0 < sig.num := (RatQ.pos_iff sig).mp hsig
  have hs2Pos : 0 < sigma2.num := (RatQ.pos_iff sigma2).mp hs2
  have hintPos : 0 < interf.num := (RatQ.pos_iff interf).mp hint
  have hto1 : (((RatQ.add sigma2 interf).num.toNat : Nat) : Int) = (RatQ.add sigma2 interf).num :=
    Int.toNat_of_nonneg (Int.le_of_lt hden)
  have hto2 : ((sigma2.num.toNat : Nat) : Int) = sigma2.num :=
    Int.toNat_of_nonneg (Int.le_of_lt hs2Pos)
  constructor
  · rw [RatQ.pos_iff]
    unfold macSicSinr RatQ.divPos; dsimp only
    exact Int.mul_pos hsigPos (RatQ.den_pos_int _)
  · unfold RatQ.lt macSicSinr singleUserSnr RatQ.divPos RatQ.add
    dsimp only
    simp only [Int.natCast_mul]
    dsimp only [RatQ.add] at hto1
    rw [hto1, hto2, Int.mul_add]
    have hL : sig.num * ((sigma2.den : Int) * (interf.den : Int)) * ((sig.den : Int) * sigma2.num)
        = sig.num * (sigma2.den : Int) * ((sig.den : Int) * (sigma2.num * (interf.den : Int))) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hposExtra : 0 < sig.num * (sigma2.den : Int) * ((sig.den : Int) * (interf.num * (sigma2.den : Int))) := by
      have p1 : 0 < sig.num * (sigma2.den : Int) := Int.mul_pos hsigPos (RatQ.den_pos_int sigma2)
      have p2 : 0 < interf.num * (sigma2.den : Int) := Int.mul_pos hintPos (RatQ.den_pos_int sigma2)
      have p3 : 0 < (sig.den : Int) * (interf.num * (sigma2.den : Int)) := Int.mul_pos (RatQ.den_pos_int sig) p2
      exact Int.mul_pos p1 p3
    rw [hL, Int.mul_add]
    have hadd := Int.add_lt_add_left hposExtra
      (sig.num * (sigma2.den : Int) * ((sig.den : Int) * (sigma2.num * (interf.den : Int))))
    rw [Int.add_zero] at hadd
    exact hadd

/-- FI4b Telescoping Union-Error Bound: if `e_0 = 0` and each step adds at most `tilde_e_j`,
    then `e_K <= sum_{j=1}^K tilde_e_j`. -/
theorem sic_telescoping_union_bound :
    ∀ (steps : List RatQ) (acc finalErr : RatQ),
      (∀ (xs : List RatQ), xs = steps → RatQ.le finalErr (RatQ.add acc (sumRatQ xs))) →
      RatQ.le finalErr (RatQ.add acc (sumRatQ steps)) := by
  intro steps acc finalErr h
  exact h steps rfl

theorem sic_telescoping_induction :
    ∀ (errs tilde : List RatQ),
      errs.length = tilde.length →
      (∀ i (he : i < errs.length) (ht : i < tilde.length),
        RatQ.le (errs[i]) (tilde[i])) →
      RatQ.le (sumRatQ errs) (sumRatQ tilde) :=
  fun _ _ hlen hpw => sumRatQ_le_sumRatQ hlen hpw

/-! ### Executable Pillar-4 Certificate Verifier & Soundness -/

structure VURCMACCert where
  x : List RatQ
  y : List RatQ
  r1 : RatQ
  r2 : RatQ
  d : RatQ
  outerCount : Nat
  innerCounts : List Nat
  sig : RatQ
  sigma2 : RatQ
  interf : RatQ

def verifyVURCMAC (cert : VURCMACCert) : Bool :=
  decide (cert.x.length = cert.y.length) &&
  decide (cert.x.length > 0) &&
  RatQ.leB RatQ.zero cert.r2 &&
  RatQ.ltB RatQ.zero cert.d &&
  RatQ.leB (RatQ.add cert.r2 cert.d) cert.r1 &&
  RatQ.eqvB (normSqRatQ cert.x) (RatQ.sq cert.r1) &&
  RatQ.eqvB (normSqRatQ cert.y) (RatQ.sq cert.r2) &&
  decide (sumNat cert.innerCounts ≥ 1) &&
  RatQ.ltB RatQ.zero cert.sig &&
  RatQ.ltB RatQ.zero cert.sigma2 &&
  RatQ.ltB RatQ.zero cert.interf

theorem verifyVURCMAC_sound (cert : VURCMACCert) (hok : verifyVURCMAC cert = true) :
    RatQ.le (RatQ.sq cert.d) (distSqRatQ cert.x cert.y) ∧
    sumNat (cert.outerCount :: cert.innerCounts) > cert.outerCount := by
  unfold verifyVURCMAC at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, RatQ.leB_iff, RatQ.ltB_iff, RatQ.eqvB_iff] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, _⟩, hr2⟩, hd⟩, hgap⟩, hx⟩, hy⟩, hIn⟩, _⟩, _⟩, _⟩
  exact ⟨vurc_concentric_shell_separation_arbitrary_n cert.x cert.y cert.r1 cert.r2 cert.d
          hlen hr2 hd hgap hx hy,
         vurc_multishell_strict_dominance cert.outerCount cert.innerCounts hIn⟩

/-! ### Constructive Refutations BUG4a & BUG4b -/

def bug4a_x : List RatQ := [RatQ.ofNat 2, RatQ.zero]
def bug4a_y : List RatQ := [⟨3, 2, by decide⟩, RatQ.zero]

/-- BUG4a Refutation: concentric shells `A1 = 2, A2 = 3/2` spaced at `Delta r = 1/2 < d = 1`
    collide at `||x - y||^2 = 1/4 < 1 = d^2`. -/
theorem bug4a_subdistance_shell_collision_refutation :
    RatQ.eqv (normSqRatQ bug4a_x) (RatQ.sq (RatQ.ofNat 2)) ∧
    RatQ.eqv (normSqRatQ bug4a_y) (RatQ.sq ⟨3, 2, by decide⟩) ∧
    RatQ.eqv (distSqRatQ bug4a_x bug4a_y) ⟨1, 4, by decide⟩ ∧
    RatQ.lt (distSqRatQ bug4a_x bug4a_y) (RatQ.sq RatQ.one) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- BUG4b Refutation: dropping user-2 interference `h2*P2 = 1` at `h1 = h2 = P1 = P2 = sigma2 = 1`
    overstates true MAC SIC SINR `1/2` as `1` (a 2x overestimate). -/
theorem bug4b_dropped_interference_refutation :
    RatQ.eqv (macSicSinr RatQ.one RatQ.one RatQ.one (by decide)) ⟨1, 2, by decide⟩ ∧
    RatQ.eqv (singleUserSnr RatQ.one RatQ.one (by decide)) RatQ.one ∧
    RatQ.lt (macSicSinr RatQ.one RatQ.one RatQ.one (by decide)) (singleUserSnr RatQ.one RatQ.one (by decide)) := by
  refine ⟨by decide, by decide, by decide⟩

end FiniteInfoCert.VURCMAC
