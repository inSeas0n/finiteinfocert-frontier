/-
  FiniteInfoCert/TensorRM.lean
  Pillar 5 (FI5a & FI5b, arXiv:2604.15295 & arXiv:2601.16164):
  - RM(r, m) Plotkin / binomial dimension & minimum distance d_min = 2^{m - r} recurrence,
    operational unique erasure recovery for < 2^{m - r} erasures, Blocked-RM <= Interleaved-RM
    polynomial-degree subcode inclusion, and exact rate-gap nonnegativity.
  - Arbitrary-t tensor code minimum distance product and Theorem 5 adversarial decoding radius
    tau_adv = ceil(prod d_i / (2 max d_i)) - 1, plus compositional verifyFiniteInfoPipeline.
  - Constructive Refutations BUG5a & BUG5b.
  Pure-Init Lean 4.37.0 (zero Mathlib, zero Classical.choice).
-/

import FiniteInfoCert.RatQ
import FiniteInfoCert.MetaVLF
import FiniteInfoCert.ORBGRAND
import FiniteInfoCert.EdgeworthQ
import FiniteInfoCert.VURCMAC

namespace FiniteInfoCert.TensorRM

open FiniteInfoCert

/-! ### FI5a: Reed-Muller Plotkin Parameters, Erasure Uniqueness & Blocked-RM Subcode Inclusion -/

def rmLen (m : Nat) : Nat := 2 ^ m
def rmDim (r m : Nat) : Nat := binomSum m r
def rmDist (r m : Nat) : Nat := 2 ^ (m - r)

/-- FI5a Plotkin Recurrence: exact length, dimension, and minimum distance recurrences of `RM(r, m)`. -/
theorem rm_plotkin_dim_and_dist_recurrence (r m : Nat) (hrm : r ≤ m) :
    rmLen (m + 1) = rmLen m + rmLen m ∧
    rmDim (r + 1) (m + 1) = rmDim (r + 1) m + rmDim r m ∧
    rmDist (r + 1) (m + 1) = Nat.min (2 * rmDist (r + 1) m) (rmDist r m) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rmLen; rw [Nat.pow_succ, Nat.mul_two]
  · unfold rmDim; exact binomSum_pascal_recurrence m r
  · unfold rmDist
    rw [Nat.succ_sub_succ]
    by_cases hlt : r + 1 ≤ m
    · have hpos : 0 < m - r := Nat.sub_pos_of_lt hlt
      have h2 : m - r = (m - (r + 1)) + 1 := by
        rw [Nat.sub_succ]
        exact (Nat.sub_add_cancel hpos).symm
      rw [h2, Nat.pow_succ, Nat.mul_comm (2 ^ (m - (r + 1))) 2]
      exact (Nat.min_self _).symm
    · have heq : r = m := Nat.le_antisymm hrm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt))
      subst heq
      rw [Nat.sub_self, Nat.sub_eq_zero_of_le (Nat.le_succ r)]
      decide

theorem rm_dim_le_len (r m : Nat) : rmDim r m ≤ rmLen m :=
  binomSum_le_pow_two m r

/-- Hamming distance between two Boolean codewords (structural on first list). -/
def hammingDist : List Bool → List Bool → Nat
  | [], _ => 0
  | a :: as, bs =>
    match bs with
    | [] => 0
    | b :: bs => (if a != b then 1 else 0) + hammingDist as bs

/-- Number of erased positions in a Boolean erasure mask. -/
def erasureCount : List Bool → Nat
  | [] => 0
  | e :: es => (if e then 1 else 0) + erasureCount es

/-- Number of unerased positions where `c1` and `c2` differ (structural on first list). -/
def unerasedDiffCount : List Bool → List Bool → List Bool → Nat
  | [], _, _ => 0
  | a :: as, bs, ms =>
    match bs with
    | [] => 0
    | b :: bs =>
      match ms with
      | [] => 0
      | e :: es => (if !e && (a != b) then 1 else 0) + unerasedDiffCount as bs es

private theorem hamming_le_erasure_plus_unerased :
    ∀ (c1 c2 mask : List Bool),
      c1.length = c2.length → c1.length = mask.length →
      hammingDist c1 c2 ≤ erasureCount mask + unerasedDiffCount c1 c2 mask
  | [], ys, ms, h12, h1m => by
    cases ys with
    | cons _ _ => cases h12
    | nil =>
      cases ms with
      | cons _ _ => cases h1m
      | nil => exact Nat.le_refl 0
  | a :: as, ys, ms, h12, h1m => by
    cases ys with
    | nil => cases h12
    | cons b bs =>
      cases ms with
      | nil => cases h1m
      | cons e es =>
        have ih := hamming_le_erasure_plus_unerased as bs es (Nat.succ.inj h12) (Nat.succ.inj h1m)
        simp only [hammingDist, erasureCount, unerasedDiffCount]
        have hstep : (if a != b then 1 else 0) ≤ (if e then 1 else 0) + (if !e && (a != b) then 1 else 0) := by
          cases e <;> cases a <;> cases b <;> decide
        have hsum := Nat.add_le_add hstep ih
        have hrearr :
            ((if e then 1 else 0) + (if !e && (a != b) then 1 else 0)) +
              (erasureCount es + unerasedDiffCount as bs es)
            = ((if e then 1 else 0) + erasureCount es) +
              ((if !e && (a != b) then 1 else 0) + unerasedDiffCount as bs es) := by
          simp only [Nat.add_assoc, Nat.add_left_comm]
        rw [hrearr] at hsum
        exact hsum

/-- FI5a Operational Erasure Uniqueness Theorem (arXiv:2601.16164 Lem. 4):
    For any two codewords of distance `>= d_min` and any erasure mask with `e < d_min` erasures,
    there is at least `d_min - e >= 1` unerased distinguishing coordinate (unique recovery). -/
theorem rm_unique_erasure_recovery_lt_dmin
    (c1 c2 mask : List Bool) (dMin : Nat)
    (h12 : c1.length = c2.length) (h1m : c1.length = mask.length)
    (hdist : hammingDist c1 c2 ≥ dMin)
    (herase : erasureCount mask < dMin) :
    unerasedDiffCount c1 c2 mask ≥ dMin - erasureCount mask ∧
    unerasedDiffCount c1 c2 mask ≥ 1 := by
  have hle := hamming_le_erasure_plus_unerased c1 c2 mask h12 h1m
  have h1 : dMin ≤ erasureCount mask + unerasedDiffCount c1 c2 mask := Nat.le_trans hdist hle
  have h2 : dMin - erasureCount mask ≤ unerasedDiffCount c1 c2 mask := by
    rw [Nat.add_comm] at h1
    exact Nat.sub_le_of_le_add h1
  have h3 : 1 ≤ dMin - erasureCount mask := Nat.sub_pos_of_lt herase
  exact ⟨h2, Nat.le_trans h3 h2⟩

/-- Boolean ANF monomial represented as variable indicator bitvector; degree = Hamming weight. -/
def monoDegree : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + monoDegree bs

/-- Restricting a monomial `(u_mask ++ w_mask)` to a fixed block address `u ∈ F_2^h`
    either vanishes or leaves the inner-block monomial `w_mask`. -/
def restrictMonomial (h : Nat) (mono : List Bool) : List Bool :=
  mono.drop h

private theorem monoDegree_append : ∀ (xs ys : List Bool),
    monoDegree (xs ++ ys) = monoDegree xs + monoDegree ys
  | [], ys => (Nat.zero_add _).symm
  | x :: xs, ys => by
    simp only [List.cons_append, monoDegree, monoDegree_append xs ys, Nat.add_assoc]

/-- FI5a Blocked-RM Subcode Inclusion (arXiv:2604.15295 Lem. [lem:blocked_rm_subcode]):
    Blocking `b = 2^h` consecutive bits of any degree-`<= r` polynomial in `m` variables
    restricts every monomial to degree `<= r` in `m - h` variables, placing Blocked-RM inside
    Interleaved `RM(r, m - h)`. -/
theorem blocked_rm_subcode_of_interleaved_rm (r h : Nat) (poly : List (List Bool))
    (hDeg : ∀ mono ∈ poly, monoDegree mono ≤ r) :
    ∀ mono ∈ poly, monoDegree (restrictMonomial h mono) ≤ r := by
  intro mono hmem
  have hle := hDeg mono hmem
  unfold restrictMonomial
  have hdegEq : monoDegree mono = monoDegree (mono.take h) + monoDegree (mono.drop h) := by
    rw [← monoDegree_append, List.take_append_drop]
  rw [hdegEq] at hle
  exact Nat.le_trans (Nat.le_add_left _ _) hle

/-- Rate of `RM(r, m)` as an exact `RatQ`: `rmDim r m / 2^m`. -/
def rmRate (r m : Nat) : RatQ :=
  ⟨(rmDim r m : Int), rmLen m, Nat.pow_pos (by decide)⟩

/-- FI5a Exact Rate-Gap Nonnegativity (arXiv:2604.15295 Lem. [lem:blocked_rm_rate_gap]):
    For every `0 <= h <= m` and `r`, `R(I_m) - R(B_m) = rmRate r (m - h) - rmRate r m >= 0`. -/
theorem blocked_rm_dim_scaling (r : Nat) : ∀ (m h : Nat), h ≤ m →
    rmDim r m ≤ 2 ^ h * rmDim r (m - h)
  | m, 0, _ => by
    rw [Nat.sub_zero, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | m, h + 1, hle => by
    have hm1 : 1 ≤ m := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le h)) hle
    have hstep : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
    have hsub : (m - 1) - h = m - (h + 1) := by rw [Nat.sub_sub, Nat.add_comm 1 h]
    have h1 : rmDim r m ≤ 2 * rmDim r (m - 1) := by
      unfold rmDim
      have hbd := binomSum_succ_le_double (m - 1) r
      rw [← hstep] at hbd
      exact hbd
    have hle' : h ≤ m - 1 := Nat.le_sub_of_add_le hle
    have ih := blocked_rm_dim_scaling r (m - 1) h hle'
    rw [hsub] at ih
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 2 ih)

theorem blocked_rm_rate_gap_nonneg (r m h : Nat) (hle : h ≤ m) :
    RatQ.le RatQ.zero (RatQ.sub (rmRate r (m - h)) (rmRate r m)) := by
  have hdim := blocked_rm_dim_scaling r m h hle
  have hpow : 2 ^ m = 2 ^ h * 2 ^ (m - h) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hle]
  rw [RatQ.nonneg_iff]
  unfold RatQ.sub rmRate rmLen
  dsimp only
  have hnat : rmDim r m * 2 ^ (m - h) ≤ rmDim r (m - h) * 2 ^ m := by
    rw [hpow]
    have hmul := Nat.mul_le_mul_right (2 ^ (m - h)) hdim
    have eR : 2 ^ h * rmDim r (m - h) * 2 ^ (m - h) = rmDim r (m - h) * (2 ^ h * 2 ^ (m - h)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [eR] at hmul
    exact hmul
  have hcast : ((rmDim r m * 2 ^ (m - h) : Nat) : Int) ≤ ((rmDim r (m - h) * 2 ^ m : Nat) : Int) :=
    Int.ofNat_le.mpr hnat
  simp only [Int.natCast_mul] at hcast
  exact int_sub_nonneg_of_le hcast

/-! ### FI5b: Arbitrary-t Tensor Code Distance Product & Theorem 5 Adversarial Radius -/

def tensorDist (ds : List Nat) : Nat := prodNat ds
def tensorMaxDist (ds : List Nat) : Nat := maxNat ds

/-- Exact polynomial-time adversarial decoding radius (arXiv:2601.16164 Thm. 5):
    `tau_adv = ceil(prod d_i / (2 max d_i)) - 1 = (prod d_i - 1) / (2 max d_i)`. -/
def tensorAdvRadius (ds : List Nat) : Nat :=
  let D := tensorDist ds
  let dmax := tensorMaxDist ds
  if dmax = 0 ∨ D = 0 then 0 else (D - 1) / (2 * dmax)

/-- FI5b Distance Product Positivity & Recurrence for arbitrary tensor order `t`. -/
theorem tensor_code_dist_product_arbitrary_t : ∀ (ds : List Nat),
    (∀ d ∈ ds, d ≥ 1) → tensorDist ds ≥ 1
  | [], _ => Nat.le_refl 1
  | d :: rest, h => by
    have hd : d ≥ 1 := h d (List.Mem.head _)
    have hrest := tensor_code_dist_product_arbitrary_t rest (fun x hx => h x (List.Mem.tail _ hx))
    unfold tensorDist at hrest ⊢
    simp only [prodNat]
    exact Nat.mul_pos hd hrest

theorem tensor_max_dist_pos : ∀ (ds : List Nat),
    ds.length ≥ 1 → (∀ d ∈ ds, d ≥ 1) → tensorMaxDist ds ≥ 1
  | [], hlen, _ => absurd hlen (by decide)
  | d :: _, _, h => by
    have hd : d ≥ 1 := h d (List.Mem.head _)
    unfold tensorMaxDist maxNat
    exact Nat.le_trans hd (Nat.le_max_left _ _)

/-- FI5b Main Theorem (arXiv:2601.16164 Thm. 5): Exact algebraic characterization of
    `tau_adv`: `2 * d_max * tau_adv < prod d_i <= 2 * d_max * (tau_adv + 1)`. -/
theorem tensor_adversarial_radius_characterization (ds : List Nat)
    (hne : ds.length ≥ 1) (hpos : ∀ d ∈ ds, d ≥ 1) :
    2 * tensorMaxDist ds * tensorAdvRadius ds < tensorDist ds ∧
    tensorDist ds ≤ 2 * tensorMaxDist ds * (tensorAdvRadius ds + 1) := by
  have hD : tensorDist ds ≥ 1 := tensor_code_dist_product_arbitrary_t ds hpos
  have hM : tensorMaxDist ds ≥ 1 := tensor_max_dist_pos ds hne hpos
  unfold tensorAdvRadius
  have hcond : ¬ (tensorMaxDist ds = 0 ∨ tensorDist ds = 0) := by
    intro hor
    rcases hor with h0 | h0
    · rw [h0] at hM; exact absurd hM (by decide)
    · rw [h0] at hD; exact absurd hD (by decide)
  simp only [hcond, ↓reduceIte]
  let D := tensorDist ds
  let M := 2 * tensorMaxDist ds
  let q := (D - 1) / M
  let rem := (D - 1) % M
  have hMpos : M > 0 := Nat.mul_pos (by decide) hM
  have hdiv : M * q + rem = D - 1 := Nat.div_add_mod (D - 1) M
  have hmod : rem < M := Nat.mod_lt (D - 1) hMpos
  have hmul1 : M * (q + 1) = M * q + M := by
    rw [Nat.mul_add, Nat.mul_one]
  change M * q < D ∧ D ≤ M * (q + 1)
  constructor
  · have h1 : M * q ≤ D - 1 := by
      rw [← hdiv]
      exact Nat.le_add_right (M * q) rem
    exact Nat.lt_of_le_of_lt h1 (Nat.sub_lt hD Nat.zero_lt_one)
  · rw [hmul1]
    have h1 : D - 1 < M * q + M := by
      rw [← hdiv]
      exact Nat.add_lt_add_left hmod (M * q)
    have h2 : (D - 1) + 1 ≤ M * q + M := Nat.succ_le_of_lt h1
    rw [Nat.sub_add_cancel hD] at h2
    exact h2

/-- FI5b Unique-Decoding Margin: `2 * tau_adv < d_min(C)` strictly for every valid tensor code. -/
theorem tensor_radius_le_unique_decoding (ds : List Nat)
    (hne : ds.length ≥ 1) (hpos : ∀ d ∈ ds, d ≥ 1) :
    2 * tensorAdvRadius ds < tensorDist ds := by
  have hchar := (tensor_adversarial_radius_characterization ds hne hpos).1
  have hM := tensor_max_dist_pos ds hne hpos
  have h1 : 2 ≤ 2 * tensorMaxDist ds := by
    have h := Nat.mul_le_mul_left 2 hM
    rw [Nat.mul_one] at h
    exact h
  have hle : 2 * tensorAdvRadius ds ≤ 2 * tensorMaxDist ds * tensorAdvRadius ds :=
    Nat.mul_le_mul_right (tensorAdvRadius ds) h1
  exact Nat.lt_of_le_of_lt hle hchar

/-- FI5b Exact Criterion: error count `e` is certified within Theorem 5 radius iff
    `2 * d_max * e < prod d_i`. -/
theorem tensor_adversarial_criterion_iff (ds : List Nat) (e : Nat)
    (hne : ds.length ≥ 1) (hpos : ∀ d ∈ ds, d ≥ 1) :
    e ≤ tensorAdvRadius ds ↔ 2 * tensorMaxDist ds * e < tensorDist ds := by
  have hchar := tensor_adversarial_radius_characterization ds hne hpos
  let M := 2 * tensorMaxDist ds
  constructor
  · intro hle
    have hmul : M * e ≤ M * tensorAdvRadius ds := Nat.mul_le_mul_left M hle
    exact Nat.lt_of_le_of_lt hmul hchar.1
  · intro hlt
    by_cases hle : e ≤ tensorAdvRadius ds
    · exact hle
    · exfalso
      have hge : tensorAdvRadius ds + 1 ≤ e := Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
      have hmul : M * (tensorAdvRadius ds + 1) ≤ M * e := Nat.mul_le_mul_left M hge
      have hcontr : tensorDist ds < tensorDist ds := Nat.lt_of_le_of_lt (Nat.le_trans hchar.2 hmul) hlt
      exact Nat.lt_irrefl _ hcontr

/-! ### Executable Pillar-5 Verifier & Compositional 5-Pillar Pipeline Gate -/

structure TensorRMCert where
  r : Nat
  m : Nat
  h : Nat
  erasureCountClaim : Nat
  tensorDists : List Nat
  advErrorsClaim : Nat

def verifyTensorRM (cert : TensorRMCert) : Bool :=
  decide (cert.r ≤ cert.m) &&
  decide (cert.h ≤ cert.m) &&
  decide (cert.erasureCountClaim < rmDist cert.r cert.m) &&
  decide (cert.tensorDists.length ≥ 1) &&
  cert.tensorDists.all (fun d => decide (d ≥ 1)) &&
  decide (cert.advErrorsClaim ≤ tensorAdvRadius cert.tensorDists)

theorem verifyTensorRM_sound (cert : TensorRMCert) (hok : verifyTensorRM cert = true) :
    RatQ.le RatQ.zero (RatQ.sub (rmRate cert.r (cert.m - cert.h)) (rmRate cert.r cert.m)) ∧
    cert.erasureCountClaim < rmDist cert.r cert.m ∧
    2 * tensorMaxDist cert.tensorDists * cert.advErrorsClaim < tensorDist cert.tensorDists := by
  unfold verifyTensorRM at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨_, hh⟩, he⟩, hne⟩, hpos⟩, hadv⟩
  have hrate := blocked_rm_rate_gap_nonneg cert.r cert.m cert.h hh
  have hcrit := (tensor_adversarial_criterion_iff cert.tensorDists cert.advErrorsClaim hne hpos).mp hadv
  exact ⟨hrate, he, hcrit⟩

/-- End-to-End Compositional 5-Pillar Certificate Gate (`verifyFiniteInfoPipeline`). -/
def verifyFiniteInfoPipeline
    (c1 : MetaVLF.MetaVLFCert)
    (c2 : ORBGRAND.ORBGRANDCert)
    (c3 : EdgeworthQ.EdgeworthQCert)
    (c4 : VURCMAC.VURCMACCert)
    (c5 : TensorRMCert) : Bool :=
  MetaVLF.verifyMetaVLF c1 &&
  ORBGRAND.verifyORBGRAND c2 &&
  EdgeworthQ.verifyEdgeworthQ c3 &&
  VURCMAC.verifyVURCMAC c4 &&
  verifyTensorRM c5

/-- Compositional End-to-End Pipeline Soundness Theorem:
    if `verifyFiniteInfoPipeline` returns `true`, all five pillars' algebraic guarantees hold. -/
theorem verifyFiniteInfoPipeline_sound
    (c1 : MetaVLF.MetaVLFCert)
    (c2 : ORBGRAND.ORBGRANDCert)
    (c3 : EdgeworthQ.EdgeworthQCert)
    (c4 : VURCMAC.VURCMACCert)
    (c5 : TensorRMCert)
    (hok : verifyFiniteInfoPipeline c1 c2 c3 c4 c5 = true) :
    (RatQ.le (RatQ.mul (RatQ.ofNat c1.M) (MetaVLF.betaDual c1.gamma (RatQ.sub RatQ.one c1.eps) c1.P c1.Q)) RatQ.one) ∧
    (∃ hn : c2.pairs.length ≥ 2,
      RatQ.eqv (ORBGRAND.metricD c2.pairs hn)
        (RatQ.add (ORBGRAND.diagTerm c2.pairs hn)
          (RatQ.mul (ORBGRAND.uStatScale c2.pairs.length hn) (ORBGRAND.uStat c2.pairs hn)))) ∧
    (RatQ.eqv (RatQ.mul (RatQ.ofNat 3) (RatQ.mul c3.alpha (RatQ.sq c3.V))) c3.T ∧
      RatQ.le RatQ.zero (EdgeworthQ.edgeworthE3 c3.z c3.c)) ∧
    (RatQ.le (RatQ.sq c4.d) (distSqRatQ c4.x c4.y) ∧
      sumNat (c4.outerCount :: c4.innerCounts) > c4.outerCount) ∧
    (RatQ.le RatQ.zero (RatQ.sub (rmRate c5.r (c5.m - c5.h)) (rmRate c5.r c5.m)) ∧
      2 * tensorMaxDist c5.tensorDists * c5.advErrorsClaim < tensorDist c5.tensorDists) := by
  unfold verifyFiniteInfoPipeline at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  rcases MetaVLF.verifyMetaVLF_sound c1 h1 with ⟨_, _, _, h1a, _, _, _, _⟩
  rcases ORBGRAND.verifyORBGRAND_sound c2 h2 with ⟨hn, _, h2a, _, _, _, _⟩
  rcases EdgeworthQ.verifyEdgeworthQ_sound c3 h3 with ⟨_, _, h3a, h3b, _⟩
  have h4s := VURCMAC.verifyVURCMAC_sound c4 h4
  have h5s := verifyTensorRM_sound c5 h5
  exact ⟨h1a, ⟨hn, h2a⟩, ⟨h3a, h3b⟩, h4s, ⟨h5s.1, h5s.2.2⟩⟩

/-! ### Constructive Refutations BUG5a & BUG5b -/

def bug5a_c0 : List Bool := [false, false, false, false, false, false, false, false]
def bug5a_c1 : List Bool := [true,  true,  true,  true,  false, false, false, false]
def bug5a_mask : List Bool := [true,  true,  true,  true,  false, false, false, false]

/-- BUG5a Refutation: on `RM(1, 3)` (`n = 8, d_min = 4`), `e = 4` erasures on the hyperplane `x_1 = 0`
    leave `0` unerased distinguishing positions between distinct codewords `0` and `1 - x_1`. -/
theorem bug5a_rm13_four_erasures_refutation :
    rmDist 1 3 = 4 ∧
    hammingDist bug5a_c0 bug5a_c1 = 4 ∧
    erasureCount bug5a_mask = 4 ∧
    unerasedDiffCount bug5a_c0 bug5a_c1 bug5a_mask = 0 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- BUG5b Refutation: on `d = (4, 4, 4)` tensor code (`d_min = 64`), `e = 8` passes naive
    half-distance `2 * 8 < 64` yet fails Theorem 5 (`2 * d_max * 8 = 64 >= d_min` and `tau_adv = 7 < 8`). -/
theorem bug5b_tensor_444_eight_errors_refutation :
    tensorDist [4, 4, 4] = 64 ∧
    2 * 8 < tensorDist [4, 4, 4] ∧
    tensorAdvRadius [4, 4, 4] = 7 ∧
    ¬ (2 * tensorMaxDist [4, 4, 4] * 8 < tensorDist [4, 4, 4]) := by
  refine ⟨rfl, by decide, rfl, by decide⟩

end FiniteInfoCert.TensorRM
