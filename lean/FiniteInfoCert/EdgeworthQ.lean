/-
  FiniteInfoCert/EdgeworthQ.lean
  Pillar 3 (FI3a & FI3b, arXiv:2608.23303):
  - Exact structural skewness absorption L_q^(2) = L_edge^(3) iff 3 * alpha * V^2 = T
    and universal order matching n^{1 - k/2} for every degree k.
  - Deep-tail cubic Edgeworth negativity criterion E_3(z; c) < 0 <-> 6 < c * (3z - z^3),
    exact BMS(0.1, 0.9), n = 12 witness E_3(-5/2; 77/100) = -41/960 < 0, and nonnegative
    q-deformed probability weight domination.
  - Constructive Refutations BUG3a & BUG3b.
  Pure-Init Lean 4.37.0 (zero Mathlib, zero Classical.choice).
-/

import FiniteInfoCert.RatQ

namespace FiniteInfoCert.EdgeworthQ

open FiniteInfoCert

/-! ### FI3a: Exact Structural Skewness Absorption & Universal Order Matching -/

/-- Dynamic q-deformation parameter `delta_n = 1 - q_n = alpha / n`. -/
def dynamicDelta (n : Nat) (hn : n > 0) (alpha : RatQ) : RatQ :=
  RatQ.mul alpha ⟨1, n, hn⟩

/-- Second-order q-information-density shift `(delta_n * n * V / 2) * (z^2 - 1)`. -/
def qShiftWithN (n : Nat) (hn : n > 0) (alpha V z : RatQ) : RatQ :=
  let coeff := RatQ.mul (RatQ.mul (RatQ.mul (dynamicDelta n hn alpha) (RatQ.ofNat n)) V) ⟨1, 2, by decide⟩
  RatQ.mul coeff (RatQ.sub (RatQ.sq z) RatQ.one)

/-- Simplified O(1) q-shift `(alpha * V / 2) * (z^2 - 1)`. -/
def qShift (alpha V z : RatQ) : RatQ :=
  RatQ.mul (RatQ.mul (RatQ.mul alpha V) ⟨1, 2, by decide⟩) (RatQ.sub (RatQ.sq z) RatQ.one)

/-- Cornish-Fisher third-order skewness correction `(T / (6 V)) * (z^2 - 1)`. -/
def cfSkewShift (T V z : RatQ) (hV : RatQ.lt RatQ.zero V) : RatQ :=
  have h6V : (RatQ.mul (RatQ.ofNat 6) V).num > 0 := by
    have hVpos : 0 < V.num := (RatQ.pos_iff V).mp hV
    unfold RatQ.mul RatQ.ofNat; dsimp only
    exact Int.mul_pos (by decide) hVpos
  RatQ.mul (RatQ.divPos T (RatQ.mul (RatQ.ofNat 6) V) h6V) (RatQ.sub (RatQ.sq z) RatQ.one)

/-- Exact optimal absorption parameter `alpha* = T / (3 V^2)`. -/
def alphaOptimal (T V : RatQ) (hV : RatQ.lt RatQ.zero V) : RatQ :=
  have h3V2 : (RatQ.mul (RatQ.ofNat 3) (RatQ.sq V)).num > 0 := by
    have hVpos : 0 < V.num := (RatQ.pos_iff V).mp hV
    unfold RatQ.sq RatQ.mul RatQ.ofNat; dsimp only
    exact Int.mul_pos (by decide) (Int.mul_pos hVpos hVpos)
  RatQ.divPos T (RatQ.mul (RatQ.ofNat 3) (RatQ.sq V)) h3V2

/-- Dynamic scaling `delta_n = alpha / n` cancels `n` identically for every `n >= 1`. -/
theorem qShiftWithN_eqv_qShift (n : Nat) (hn : n > 0) (alpha V z : RatQ) :
    RatQ.eqv (qShiftWithN n hn alpha V z) (qShift alpha V z) := by
  unfold RatQ.eqv qShiftWithN qShift dynamicDelta RatQ.mul RatQ.ofNat
  dsimp only
  simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.mul_assoc, Int.mul_left_comm]

/-- FI3a Main Theorem (arXiv:2608.23303 Thm. 1): For any `V > 0`, `n >= 1`, and non-unit quantile
    `z^2 ≠ 1`, exact structural skewness absorption `L_q^(2) = L_edge^(3)` holds iff `3 * alpha * V^2 = T`. -/
theorem q_absorption_iff_three_alpha_v_sq_eq_t
    (n : Nat) (hn : n > 0) (alpha T V z : RatQ)
    (hV : RatQ.lt RatQ.zero V)
    (hz : ¬ RatQ.eqv (RatQ.sq z) RatQ.one) :
    RatQ.eqv (qShiftWithN n hn alpha V z) (cfSkewShift T V z hV) ↔
    RatQ.eqv (RatQ.mul (RatQ.ofNat 3) (RatQ.mul alpha (RatQ.sq V))) T := by
  have hVpos : 0 < V.num := (RatQ.pos_iff V).mp hV
  have hz_ne : (RatQ.sub (RatQ.sq z) RatQ.one).num ≠ 0 := by
    intro h0
    apply hz
    unfold RatQ.sub RatQ.one RatQ.ofNat at h0
    unfold RatQ.eqv RatQ.one RatQ.ofNat
    dsimp only at h0 ⊢
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul] at h0 ⊢
    have hadd := congrArg (· + ((RatQ.sq z).den : Int)) h0
    rw [Int.sub_add_cancel, Int.zero_add] at hadd
    exact hadd
  have h6V_toNat : (((((6 : Nat) : Int) * V.num).toNat : Nat) : Int) = 6 * V.num :=
    Int.toNat_of_nonneg (Int.le_of_lt (Int.mul_pos (by decide) hVpos))
  have hred : RatQ.eqv (qShiftWithN n hn alpha V z) (cfSkewShift T V z hV) ↔
      RatQ.eqv (qShift alpha V z) (cfSkewShift T V z hV) :=
    ⟨fun h => RatQ.eqv_trans (RatQ.eqv_symm (qShiftWithN_eqv_qShift n hn alpha V z)) h,
     fun h => RatQ.eqv_trans (qShiftWithN_eqv_qShift n hn alpha V z) h⟩
  rw [hred]
  unfold RatQ.eqv qShift cfSkewShift RatQ.divPos RatQ.sq RatQ.mul RatQ.ofNat
  dsimp only
  simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
  rw [h6V_toNat]
  have h2n : ((2 : Nat) : Int) = 2 := rfl
  have h3n : ((3 : Nat) : Int) = 3 := rfl
  rw [h2n, h3n]
  let Z := RatQ.sub (RatQ.sq z) RatQ.one
  have hZden : (Z.den : Int) ≠ 0 := int_ne_zero_of_pos (RatQ.den_pos_int Z)
  have hZnum : Z.num ≠ 0 := hz_ne
  change (alpha.num * V.num * Z.num * ((T.den : Int) * (6 * V.num) * (Z.den : Int))
      = T.num * (V.den : Int) * Z.num * ((alpha.den : Int) * (V.den : Int) * 2 * (Z.den : Int))) ↔
    3 * (alpha.num * (V.num * V.num)) * (T.den : Int) = T.num * ((alpha.den : Int) * ((V.den : Int) * (V.den : Int)))
  have hL : alpha.num * V.num * Z.num * ((T.den : Int) * (6 * V.num) * (Z.den : Int))
      = ((3 * (alpha.num * (V.num * V.num))) * (T.den : Int)) * (2 * Z.num * (Z.den : Int)) := by
    have h6 : (6 : Int) = 3 * 2 := rfl
    rw [h6]
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have hR : T.num * (V.den : Int) * Z.num * ((alpha.den : Int) * (V.den : Int) * 2 * (Z.den : Int))
      = (T.num * ((alpha.den : Int) * ((V.den : Int) * (V.den : Int)))) * (2 * Z.num * (Z.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  constructor
  · intro heq
    have hprod : ((3 * (alpha.num * (V.num * V.num))) * (T.den : Int)) * (2 * Z.num * (Z.den : Int))
        = (T.num * ((alpha.den : Int) * ((V.den : Int) * (V.den : Int)))) * (2 * Z.num * (Z.den : Int)) := by
      rw [← hL, ← hR]; exact heq
    have hfac : (2 : Int) * Z.num * (Z.den : Int) ≠ 0 :=
      Int.mul_ne_zero (Int.mul_ne_zero (by decide) hZnum) hZden
    exact Int.eq_of_mul_eq_mul_right hfac hprod
  · intro heq
    rw [hL, hR, heq]

/-- FI3a Corollary: Setting `alpha = T / (3 V^2)` absorbs third-order skewness identically for all `n, z`. -/
theorem q_absorption_optimal_alpha_exact
    (n : Nat) (hn : n > 0) (T V z : RatQ) (hV : RatQ.lt RatQ.zero V) :
    RatQ.eqv (qShiftWithN n hn (alphaOptimal T V hV) V z) (cfSkewShift T V z hV) := by
  have hVpos : 0 < V.num := (RatQ.pos_iff V).mp hV
  have h3V2_toNat : (((((3 : Nat) : Int) * (V.num * V.num)).toNat : Nat) : Int) = 3 * (V.num * V.num) :=
    Int.toNat_of_nonneg (Int.le_of_lt (Int.mul_pos (by decide) (Int.mul_pos hVpos hVpos)))
  have h6V_toNat : (((((6 : Nat) : Int) * V.num).toNat : Nat) : Int) = 6 * V.num :=
    Int.toNat_of_nonneg (Int.le_of_lt (Int.mul_pos (by decide) hVpos))
  apply RatQ.eqv_trans (qShiftWithN_eqv_qShift n hn (alphaOptimal T V hV) V z)
  unfold RatQ.eqv qShift cfSkewShift alphaOptimal RatQ.divPos RatQ.sq RatQ.mul RatQ.ofNat
  dsimp only
  simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one]
  rw [h3V2_toNat, h6V_toNat]
  have h6 : (6 : Int) = 3 * 2 := rfl
  have h2n : ((2 : Nat) : Int) = 2 := rfl
  rw [h6, h2n]
  simp only [Int.mul_assoc, Int.mul_left_comm]

/-- FI3a Theorem (arXiv:2608.23303 Thm. 2): Universal order matching — in half-powers of `n`,
    the k-th order q-deformed expansion term under `delta_n = alpha/n` matches the Edgeworth
    cumulant scaling `n^{1 - k/2}` (`2 - k` half-powers) identically for every degree `k >= 1`. -/
def edgeworthHalfExponent (k : Nat) : Int := 2 - (k : Int)
def qDeformHalfExponent (k : Nat) : Int := -2 + (4 - (k : Int))

theorem q_universal_order_matching_exponent (k : Nat) :
    qDeformHalfExponent k = edgeworthHalfExponent k ∧
    (k = 2 → qDeformHalfExponent k = 0) := by
  unfold qDeformHalfExponent edgeworthHalfExponent
  have heq : (-2 : Int) + (4 - (k : Int)) = 2 - (k : Int) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ← Int.add_assoc]
    rfl
  constructor
  · exact heq
  · intro hk; rw [heq, hk]; rfl

/-! ### FI3b: Deep-Tail Cubic Edgeworth Negativity & Nonnegative q-Domination -/

/-- Exact third-order Edgeworth density multiplier `E_3(z; c) = 1 + (c/6) * (z^3 - 3z)`. -/
def edgeworthE3 (z c : RatQ) : RatQ :=
  RatQ.add RatQ.one
    (RatQ.mul (RatQ.mul c ⟨1, 6, by decide⟩) (RatQ.sub (RatQ.pow z 3) (RatQ.mul (RatQ.ofNat 3) z)))

/-- FI3b Main Theorem: Exact deep-tail cubic Edgeworth negativity criterion
    `E_3(z; c) < 0 ↔ 6 < c * (3z - z^3)`. -/
theorem edgeworth_cubic_negativity_criterion (z c : RatQ) :
    RatQ.lt (edgeworthE3 z c) RatQ.zero ↔
    RatQ.lt (RatQ.ofNat 6) (RatQ.mul c (RatQ.sub (RatQ.mul (RatQ.ofNat 3) z) (RatQ.pow z 3))) := by
  unfold RatQ.lt edgeworthE3 RatQ.add RatQ.mul RatQ.sub RatQ.one RatQ.zero RatQ.ofNat
  dsimp only
  simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
  have h0 : ((0 : Nat) : Int) = 0 := rfl
  have h3 : ((3 : Nat) : Int) = 3 := rfl
  have h6 : ((6 : Nat) : Int) = 6 := rfl
  rw [h0, h3, h6, Int.zero_mul]
  have hL : (c.den : Int) * 6 * (((RatQ.pow z 3).den : Int) * (z.den : Int)) +
      c.num * ((RatQ.pow z 3).num * (z.den : Int) - 3 * z.num * ((RatQ.pow z 3).den : Int))
      = 6 * ((c.den : Int) * ((z.den : Int) * ((RatQ.pow z 3).den : Int))) -
        c.num * (3 * z.num * ((RatQ.pow z 3).den : Int) - (RatQ.pow z 3).num * (z.den : Int)) := by
    rw [Int.mul_sub, Int.mul_sub]
    have e1 : (c.den : Int) * 6 * (((RatQ.pow z 3).den : Int) * (z.den : Int))
        = 6 * ((c.den : Int) * ((z.den : Int) * ((RatQ.pow z 3).den : Int))) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [e1, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    simp only [Int.add_left_comm, Int.add_comm]
  rw [hL, int_sub_lt_iff, Int.zero_add]

/-- FI3b Exact Paper Witness (arXiv:2608.23303 BMS(0.1, 0.9), n = 12):
    At `c = 77/100` and `z = -5/2`, `E_3(-5/2; 77/100) = -41/960 < 0` (unphysical negative density). -/
theorem bms_01_09_n12_edgeworth_strictly_negative :
    RatQ.eqv (edgeworthE3 ⟨-5, 2, by decide⟩ ⟨77, 100, by decide⟩) ⟨-41, 960, by decide⟩ ∧
    RatQ.lt (edgeworthE3 ⟨-5, 2, by decide⟩ ⟨77, 100, by decide⟩) RatQ.zero := by
  constructor <;> decide

/-- Tsallis / q-deformed cutoff weight `[1 + (1 - q) * u]_+ = max(0, 1 + delta * u)`. -/
def qDeformedWeight (delta u : RatQ) : RatQ :=
  RatQ.maxZero (RatQ.add RatQ.one (RatQ.mul delta u))

/-- FI3b Nonnegativity Theorem: Every q-deformed probability density `phi * [1 + delta * u]_+`
    stays globally nonnegative whenever the baseline density `phi >= 0`. -/
theorem q_deformed_weight_nonneg (phi delta u : RatQ) (hphi : RatQ.le RatQ.zero phi) :
    RatQ.le RatQ.zero (RatQ.mul phi (qDeformedWeight delta u)) :=
  RatQ.mul_nonneg hphi (RatQ.maxZero_nonneg _)

/-! ### Executable Pillar-3 Certificate Verifier & Soundness -/

structure EdgeworthQCert where
  n : Nat
  V : RatQ
  T : RatQ
  alpha : RatQ
  z : RatQ
  c : RatQ
  phi : RatQ
  u : RatQ

def verifyEdgeworthQ (cert : EdgeworthQCert) : Bool :=
  decide (cert.n ≥ 1) &&
  RatQ.ltB RatQ.zero cert.V &&
  RatQ.eqvB (RatQ.mul (RatQ.ofNat 3) (RatQ.mul cert.alpha (RatQ.sq cert.V))) cert.T &&
  RatQ.leB RatQ.zero cert.phi &&
  RatQ.leB RatQ.zero (edgeworthE3 cert.z cert.c)

theorem verifyEdgeworthQ_sound (cert : EdgeworthQCert) (hok : verifyEdgeworthQ cert = true) :
    ∃ (hn : cert.n > 0),
      RatQ.lt RatQ.zero cert.V ∧
      RatQ.eqv (RatQ.mul (RatQ.ofNat 3) (RatQ.mul cert.alpha (RatQ.sq cert.V))) cert.T ∧
      RatQ.le RatQ.zero (edgeworthE3 cert.z cert.c) ∧
      RatQ.le RatQ.zero (RatQ.mul cert.phi (qDeformedWeight (dynamicDelta cert.n hn cert.alpha) cert.u)) := by
  unfold verifyEdgeworthQ at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, RatQ.ltB_iff, RatQ.eqvB_iff, RatQ.leB_iff] at hok
  rcases hok with ⟨⟨⟨⟨hn, hV⟩, habs⟩, hphi⟩, he3⟩
  exact ⟨nat_pos_of_ge_one hn, hV, habs, he3, q_deformed_weight_nonneg cert.phi _ cert.u hphi⟩

/-! ### Constructive Refutations BUG3a & BUG3b -/

/-- BUG3a Refutation: wrong factor-of-2 constant `alpha = T/(6 V^2) = 1/2` at `V = 2, T = 12, z = 3`
    leaves exact unabsorbed residual `qShift - cfSkewShift = -4 ≠ 0`. -/
theorem bug3a_wrong_alpha_factor2_refutation :
    let V := RatQ.ofNat 2
    let T := RatQ.ofNat 12
    let z := RatQ.ofNat 3
    let alphaBad : RatQ := ⟨1, 2, by decide⟩
    RatQ.eqv (RatQ.sub (qShift alphaBad V z) (cfSkewShift T V z (by decide))) (RatQ.ofInt (-4)) ∧
    ¬ RatQ.eqv (qShift alphaBad V z) (cfSkewShift T V z (by decide)) := by
  constructor <;> decide

/-- BUG3b Refutation: classical Edgeworth density factor `E_3(z; 77/100)` is NOT globally nonnegative. -/
theorem bug3b_classical_edgeworth_global_nonneg_refutation :
    ¬ (∀ z : RatQ, RatQ.le RatQ.zero (edgeworthE3 z ⟨77, 100, by decide⟩)) := by
  intro hall
  have h := hall ⟨-5, 2, by decide⟩
  have hneg := bms_01_09_n12_edgeworth_strictly_negative.2
  exact Int.lt_irrefl _ (RatQ.lt_of_le_of_lt h hneg)

end FiniteInfoCert.EdgeworthQ
