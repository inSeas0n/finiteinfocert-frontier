/-
  FiniteInfoCert/MetaVLF.lean
  Pillar 1 (FI1a & FI1b):
  - Discrete Finite-Blocklength Meta-Converse LP Weak Duality & Codebook Bound (arXiv:2504.07743)
  - Exact BEC VLF Optimal Stopping Time N*(M, eps; delta), Huffman Prefix Length Bounds,
    and Second-Order -C/C1 Penalty Beating Polyanskiy-Poor-Verdu's -1 (arXiv:2609.11368)
  - Constructive Refutations BUG1a & BUG1b.
  Pure-Init Lean 4.37.0 (zero Mathlib, zero Classical.choice).
-/

import FiniteInfoCert.RatQ

namespace FiniteInfoCert.MetaVLF

open FiniteInfoCert

/-! ### FI1a: Discrete Meta-Converse LP Weak Duality & Codebook Bound -/

/-- Elementwise product `zipWith RatQ.mul` (structural on first list). -/
def zipMul : List RatQ → List RatQ → List RatQ
  | [], _ => []
  | a :: as, bs =>
    match bs with
    | [] => []
    | b :: bs => RatQ.mul a b :: zipMul as bs

/-- Elementwise difference `zipWith RatQ.sub` (structural on first list). -/
def zipSub : List RatQ → List RatQ → List RatQ
  | [], _ => []
  | a :: as, bs =>
    match bs with
    | [] => []
    | b :: bs => RatQ.sub a b :: zipSub as bs

/-- Canonical dual slack vector `s_i = max(0, gamma * P_i - Q_i)` (structural on first list). -/
def canonicalSlacks (gamma : RatQ) : List RatQ → List RatQ → List RatQ
  | [], _ => []
  | p :: ps, qs =>
    match qs with
    | [] => []
    | q :: qs => RatQ.maxZero (RatQ.sub (RatQ.mul gamma p) q) :: canonicalSlacks gamma ps qs

/-- Dual lower bound `beta_dual(gamma; alpha, P, Q) = gamma * alpha - sum_i s_i`. -/
def betaDualWithSlacks (gamma alpha : RatQ) (S : List RatQ) : RatQ :=
  RatQ.sub (RatQ.mul gamma alpha) (sumRatQ S)

def betaDual (gamma alpha : RatQ) (P Q : List RatQ) : RatQ :=
  betaDualWithSlacks gamma alpha (canonicalSlacks gamma P Q)

theorem zipMul_length : ∀ (xs ys : List RatQ), xs.length = ys.length → (zipMul xs ys).length = xs.length
  | [], ys, h => by
    cases ys with
    | nil => rfl
    | cons _ _ => cases h
  | _ :: xs, ys, h => by
    cases ys with
    | nil => cases h
    | cons _ ys =>
      simp only [zipMul, List.length_cons]
      rw [zipMul_length xs ys (Nat.succ.inj h)]

theorem canonicalSlacks_length (gamma : RatQ) : ∀ (P Q : List RatQ),
    P.length = Q.length → (canonicalSlacks gamma P Q).length = P.length
  | [], qs, h => by
    cases qs with
    | nil => rfl
    | cons _ _ => cases h
  | _ :: ps, qs, h => by
    cases qs with
    | nil => cases h
    | cons _ qs =>
      simp only [canonicalSlacks, List.length_cons]
      rw [canonicalSlacks_length gamma ps qs (Nat.succ.inj h)]

/-- Pointwise dual inequality: if `0 <= t <= 1`, `0 <= s`, and `gamma * p - q <= s`,
    then `gamma * (p * t) <= q * t + s`. -/
theorem meta_converse_pointwise_step (gamma p q t s : RatQ)
    (ht0 : RatQ.le RatQ.zero t) (ht1 : RatQ.le t RatQ.one)
    (hs0 : RatQ.le RatQ.zero s)
    (hslack : RatQ.le (RatQ.sub (RatQ.mul gamma p) q) s) :
    RatQ.le (RatQ.mul gamma (RatQ.mul p t)) (RatQ.add (RatQ.mul q t) s) := by
  have h1 : RatQ.le (RatQ.mul gamma p) (RatQ.add s q) := RatQ.sub_le_iff.mp hslack
  have h2 : RatQ.le (RatQ.mul (RatQ.mul gamma p) t) (RatQ.mul (RatQ.add s q) t) :=
    RatQ.mul_le_mul_of_nonneg_right ht0 h1
  have h3 : RatQ.le (RatQ.mul s t) (RatQ.mul s RatQ.one) :=
    RatQ.mul_le_mul_of_nonneg_left hs0 ht1
  have hst : RatQ.le (RatQ.mul s t) s := by
    have hone : RatQ.eqv (RatQ.mul s RatQ.one) s := by
      unfold RatQ.eqv RatQ.mul RatQ.one RatQ.ofNat
      dsimp only
      simp only [Int.natCast_one, Int.mul_one, Int.natCast_mul]
    exact RatQ.le_trans h3 (RatQ.le_of_eqv hone)
  have hdist : RatQ.eqv (RatQ.mul (RatQ.add s q) t) (RatQ.add (RatQ.mul q t) (RatQ.mul s t)) := by
    unfold RatQ.eqv RatQ.mul RatQ.add
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : s.num * (q.den : Int) * t.num * ((q.den : Int) * (t.den : Int) * ((s.den : Int) * (t.den : Int)))
        = s.num * t.num * ((q.den : Int) * (t.den : Int)) * ((s.den : Int) * (q.den : Int) * (t.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have e2 : q.num * (s.den : Int) * t.num * ((q.den : Int) * (t.den : Int) * ((s.den : Int) * (t.den : Int)))
        = q.num * t.num * ((s.den : Int) * (t.den : Int)) * ((s.den : Int) * (q.den : Int) * (t.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [e1, e2, Int.add_comm]
  have hassoc : RatQ.eqv (RatQ.mul gamma (RatQ.mul p t)) (RatQ.mul (RatQ.mul gamma p) t) := by
    unfold RatQ.eqv RatQ.mul
    simp only [Int.natCast_mul, Int.mul_assoc]
  have hadd : RatQ.le (RatQ.add (RatQ.mul q t) (RatQ.mul s t)) (RatQ.add (RatQ.mul q t) s) :=
    RatQ.add_le_add (RatQ.le_refl _) hst
  exact RatQ.le_trans (RatQ.le_of_eqv hassoc)
    (RatQ.le_trans h2 (RatQ.le_trans (RatQ.le_of_eqv hdist) hadd))

private theorem meta_converse_sum_bound (gamma : RatQ) :
    ∀ (P Q T S : List RatQ),
      P.length = Q.length →
      P.length = T.length →
      P.length = S.length →
      (∀ t ∈ T, RatQ.le RatQ.zero t ∧ RatQ.le t RatQ.one) →
      (∀ s ∈ S, RatQ.le RatQ.zero s) →
      (∀ i (hP : i < P.length) (hQ : i < Q.length) (hS : i < S.length),
        RatQ.le (RatQ.sub (RatQ.mul gamma (P[i])) (Q[i])) (S[i])) →
      RatQ.le (RatQ.mul gamma (sumRatQ (zipMul P T))) (RatQ.add (sumRatQ (zipMul Q T)) (sumRatQ S))
  | [], Q, T, S, hPQ, hPT, hPS, _, _, _ => by
    cases Q with
    | cons _ _ => cases hPQ
    | nil =>
      cases T with
      | cons _ _ => cases hPT
      | nil =>
        cases S with
        | cons _ _ => cases hPS
        | nil =>
          simp only [zipMul, sumRatQ, RatQ.le, RatQ.mul, RatQ.add, RatQ.zero, RatQ.ofNat,
            Int.natCast_zero, Int.natCast_one, Int.mul_zero, Int.zero_mul, Int.add_zero]
          exact Int.le_refl 0
  | p :: ps, Q, T, S, hPQ, hPT, hPS, hT, hS, hSlacks => by
    cases Q with
    | nil => cases hPQ
    | cons q qs =>
      cases T with
      | nil => cases hPT
      | cons t ts =>
        cases S with
        | nil => cases hPS
        | cons s ss =>
          have ih := meta_converse_sum_bound gamma ps qs ts ss
            (Nat.succ.inj hPQ) (Nat.succ.inj hPT) (Nat.succ.inj hPS)
            (fun x hx => hT x (List.Mem.tail _ hx))
            (fun x hx => hS x (List.Mem.tail _ hx))
            (fun j hP hQ hS => hSlacks (j + 1) (Nat.succ_lt_succ hP) (Nat.succ_lt_succ hQ) (Nat.succ_lt_succ hS))
          have ht := hT t (List.Mem.head _)
          have hs := hS s (List.Mem.head _)
          have h0 := hSlacks 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          have hhead := meta_converse_pointwise_step gamma p q t s ht.1 ht.2 hs h0
          simp only [zipMul, sumRatQ]
          have hdist := RatQ.mul_add_eqv gamma (RatQ.mul p t) (sumRatQ (zipMul ps ts))
          have hadd := RatQ.add_le_add hhead ih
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
          exact RatQ.le_trans (RatQ.le_of_eqv hdist)
            (RatQ.le_trans hadd (RatQ.le_of_eqv (hswap _ _ _ _)))

/-- FI1a Theorem: Discrete Meta-Converse LP Weak Duality for arbitrary alphabet size `m`. -/
theorem meta_converse_lp_weak_duality_arbitrary_m
    (P Q T S : List RatQ) (alpha gamma : RatQ)
    (hPQ : P.length = Q.length)
    (hPT : P.length = T.length)
    (hPS : P.length = S.length)
    (hgamma : RatQ.le RatQ.zero gamma)
    (hT : ∀ t ∈ T, RatQ.le RatQ.zero t ∧ RatQ.le t RatQ.one)
    (hS : ∀ s ∈ S, RatQ.le RatQ.zero s)
    (hSlacks : ∀ i (hP : i < P.length) (hQ : i < Q.length) (hS : i < S.length),
      RatQ.le (RatQ.sub (RatQ.mul gamma (P[i])) (Q[i])) (S[i]))
    (hPower : RatQ.le alpha (sumRatQ (zipMul P T))) :
    RatQ.le (betaDualWithSlacks gamma alpha S) (sumRatQ (zipMul Q T)) := by
  unfold betaDualWithSlacks
  rw [RatQ.sub_le_iff]
  have h1 : RatQ.le (RatQ.mul gamma alpha) (RatQ.mul gamma (sumRatQ (zipMul P T))) :=
    RatQ.mul_le_mul_of_nonneg_left hgamma hPower
  have h2 := meta_converse_sum_bound gamma P Q T S hPQ hPT hPS hT hS hSlacks
  exact RatQ.le_trans h1 h2

/-- FI1a Corollary: Canonical dual `betaDual` lower-bounds every valid hypothesis test `T`. -/
theorem meta_converse_canonical_dual_sound
    (P Q T : List RatQ) (alpha gamma : RatQ)
    (hPQ : P.length = Q.length)
    (hPT : P.length = T.length)
    (hgamma : RatQ.le RatQ.zero gamma)
    (hT : ∀ t ∈ T, RatQ.le RatQ.zero t ∧ RatQ.le t RatQ.one)
    (hPower : RatQ.le alpha (sumRatQ (zipMul P T))) :
    RatQ.le (betaDual gamma alpha P Q) (sumRatQ (zipMul Q T)) := by
  have hPS : P.length = (canonicalSlacks gamma P Q).length := (canonicalSlacks_length gamma P Q hPQ).symm
  have hS0 : ∀ s ∈ canonicalSlacks gamma P Q, RatQ.le RatQ.zero s := by
    have aux : ∀ (ps qs : List RatQ), ps.length = qs.length →
        ∀ s ∈ canonicalSlacks gamma ps qs, RatQ.le RatQ.zero s := by
      intro ps qs
      induction ps generalizing qs with
      | nil => intro _ s hs; cases hs
      | cons p ps ih =>
        cases qs with
        | nil => intro h; cases h
        | cons q qs =>
          intro h s hs
          simp only [canonicalSlacks, List.mem_cons] at hs
          rcases hs with rfl | htail
          · exact RatQ.maxZero_nonneg _
          · exact ih qs (Nat.succ.inj h) s htail
    exact aux P Q hPQ
  have hSl : ∀ i (hP : i < P.length) (hQ : i < Q.length) (hS : i < (canonicalSlacks gamma P Q).length),
      RatQ.le (RatQ.sub (RatQ.mul gamma (P[i])) (Q[i])) ((canonicalSlacks gamma P Q)[i]) := by
    have aux : ∀ (ps qs : List RatQ) (i : Nat) (hp : i < ps.length) (hq : i < qs.length)
        (hs : i < (canonicalSlacks gamma ps qs).length),
        RatQ.le (RatQ.sub (RatQ.mul gamma (ps[i])) (qs[i])) ((canonicalSlacks gamma ps qs)[i]) := by
      intro ps qs
      induction ps generalizing qs with
      | nil => intro i hp; cases hp
      | cons p ps ih =>
        cases qs with
        | nil => intro i _ hq; cases hq
        | cons q qs =>
          intro i hp hq hs
          cases i with
          | zero => exact RatQ.maxZero_ge_self _
          | succ k =>
            simp only [canonicalSlacks, List.getElem_cons_succ]
            exact ih qs k (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq)
              (Nat.lt_of_succ_lt_succ (by simp only [canonicalSlacks, List.length_cons] at hs; exact hs))
    exact aux P Q
  exact meta_converse_lp_weak_duality_arbitrary_m P Q T (canonicalSlacks gamma P Q)
    alpha gamma hPQ hPT hPS hgamma hT hS0 hSl hPower

/-- FI1a Codebook Bound: if a codebook of size `M >= 1` satisfies the meta-converse
    `sum Q_i T_i <= 1 / M`, then `M * betaDual <= 1`. -/
theorem meta_converse_codebook_bound
    (M : Nat) (hM : M ≥ 1) (betaD qTest : RatQ)
    (hDual : RatQ.le betaD qTest)
    (hCode : RatQ.le qTest ⟨1, M, nat_pos_of_ge_one hM⟩) :
    RatQ.le (RatQ.mul (RatQ.ofNat M) betaD) RatQ.one := by
  have h1 : RatQ.le betaD ⟨1, M, nat_pos_of_ge_one hM⟩ := RatQ.le_trans hDual hCode
  unfold RatQ.le at h1
  unfold RatQ.le RatQ.mul RatQ.one RatQ.ofNat
  dsimp only at h1 ⊢
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one] at h1 ⊢
  rw [Int.mul_comm (M : Int) betaD.num]
  exact h1

/-! ### FI1b: Exact BEC VLF Optimal Stopping Time & Second-Order -C/C1 Penalty -/

/-- Exact Huffman prefix length `l_H(M) = k_M + 2 * (1 - 2^{k_M} / M)` as an exact `RatQ`. -/
def huffmanLen (M kM : Nat) (hM : M ≥ 2) : RatQ :=
  ⟨(kM : Int) * (M : Int) + 2 * ((M : Int) - ((2 ^ kM : Nat) : Int)), M, nat_pos_of_ge_two hM⟩

/-- FI1b Theorem: Huffman prefix length bounds `k_M <= l_H(M) < k_M + 1` whenever `2^{k_M} <= M < 2^{k_M + 1}`. -/
theorem huffman_prefix_len_bounds (M kM : Nat) (hM : M ≥ 2)
    (hlo : 2 ^ kM ≤ M) (hhi : M < 2 ^ (kM + 1)) :
    RatQ.le (RatQ.ofNat kM) (huffmanLen M kM hM) ∧
    RatQ.lt (huffmanLen M kM hM) (RatQ.ofNat (kM + 1)) := by
  have hpow : 2 ^ (kM + 1) = 2 * 2 ^ kM := by rw [Nat.pow_succ, Nat.mul_comm]
  have hloI : ((2 ^ kM : Nat) : Int) ≤ (M : Int) := Int.ofNat_le.mpr hlo
  have hhiI : (M : Int) < 2 * ((2 ^ kM : Nat) : Int) := by
    have h1 : (M : Int) < ((2 ^ (kM + 1) : Nat) : Int) := Int.ofNat_lt.mpr hhi
    rw [hpow, Int.natCast_mul] at h1
    exact h1
  constructor
  · unfold RatQ.le RatQ.ofNat huffmanLen
    dsimp only
    simp only [Int.natCast_one, Int.mul_one]
    have hdiff : (0 : Int) ≤ (M : Int) - ((2 ^ kM : Nat) : Int) := int_sub_nonneg_of_le hloI
    have h2diff : (0 : Int) ≤ 2 * ((M : Int) - ((2 ^ kM : Nat) : Int)) :=
      Int.mul_nonneg (by decide) hdiff
    have hadd := Int.add_le_add_left h2diff ((kM : Int) * (M : Int))
    rw [Int.add_zero] at hadd
    exact hadd
  · unfold RatQ.lt RatQ.ofNat huffmanLen
    dsimp only
    simp only [Int.natCast_one, Int.mul_one, Int.natCast_add, Int.add_mul, Int.one_mul]
    have hlt2 : 2 * ((M : Int) - ((2 ^ kM : Nat) : Int)) < (M : Int) := by
      rw [Int.mul_sub, int_two_mul]
      apply (int_sub_lt_iff _ _ _).mpr
      exact Int.add_lt_add_left hhiI (M : Int)
    exact Int.add_lt_add_left hlt2 ((kM : Int) * (M : Int))

/-- FI1b Theorem: Whenever `M` is not a power of 2 (`2^{k_M} < M`), `l_H(M) > k_M` strictly. -/
theorem huffman_strict_overhead_non_pow2 (M kM : Nat) (hM : M ≥ 2) (hstrict : 2 ^ kM < M) :
    RatQ.lt (RatQ.ofNat kM) (huffmanLen M kM hM) := by
  unfold RatQ.lt RatQ.ofNat huffmanLen
  dsimp only
  simp only [Int.natCast_one, Int.mul_one]
  have hpos : (0 : Int) < (M : Int) - ((2 ^ kM : Nat) : Int) :=
    int_sub_pos_of_lt (Int.ofNat_lt.mpr hstrict)
  have h2pos : (0 : Int) < 2 * ((M : Int) - ((2 ^ kM : Nat) : Int)) :=
    Int.mul_pos (by decide) hpos
  have hadd := Int.add_lt_add_left h2pos ((kM : Int) * (M : Int))
  rw [Int.add_zero] at hadd
  exact hadd

private theorem one_sub_num_pos {delta : RatQ} (hdelta : RatQ.lt delta RatQ.one) :
    (RatQ.sub RatQ.one delta).num > 0 := by
  unfold RatQ.lt RatQ.one RatQ.ofNat at hdelta
  dsimp only at hdelta
  simp only [Int.natCast_one, Int.mul_one, Int.one_mul] at hdelta
  unfold RatQ.sub RatQ.one RatQ.ofNat
  dsimp only
  simp only [Int.natCast_one, Int.one_mul, Int.mul_one]
  exact int_sub_pos_of_lt hdelta

/-- Unclamped BEC VLF formula `((M * (1 - eps) - 1) / (M - 1)) * (l_H(M) / (1 - delta))`. -/
def becVlfUnclamped (M kM : Nat) (hM : M ≥ 2) (eps delta : RatQ) (hdelta : RatQ.lt delta RatQ.one) : RatQ :=
  let numFactor := RatQ.sub (RatQ.mul (RatQ.ofNat M) (RatQ.sub RatQ.one eps)) RatQ.one
  let invM1 : RatQ := ⟨1, M - 1, nat_sub_one_pos_of_ge_two hM⟩
  let oneMinusDelta := RatQ.sub RatQ.one delta
  RatQ.mul (RatQ.mul numFactor invM1) (RatQ.divPos (huffmanLen M kM hM) oneMinusDelta (one_sub_num_pos hdelta))

/-- Exact clamped BEC VLF optimal stopping time `N*(M, eps; delta)`. -/
def becVlfOptimalTime (M kM : Nat) (hM : M ≥ 2) (eps delta : RatQ) (hdelta : RatQ.lt delta RatQ.one) : RatQ :=
  let thresh : RatQ := ⟨(M : Int) - 1, M, nat_pos_of_ge_two hM⟩
  if RatQ.leB thresh eps then RatQ.zero else becVlfUnclamped M kM hM eps delta hdelta

/-- FI1b Theorem: Exact BEC VLF optimal stopping time is always nonnegative (`N* >= 0`). -/
theorem bec_vlf_optimal_time_nonneg (M kM : Nat) (hM : M ≥ 2)
    (hlo : 2 ^ kM ≤ M) (eps delta : RatQ) (hdelta : RatQ.lt delta RatQ.one) :
    RatQ.le RatQ.zero (becVlfOptimalTime M kM hM eps delta hdelta) := by
  unfold becVlfOptimalTime
  dsimp only
  split
  · exact RatQ.le_refl RatQ.zero
  · rename_i hnot
    have hlt : RatQ.lt eps ⟨(M : Int) - 1, M, nat_pos_of_ge_two hM⟩ := by
      unfold RatQ.leB at hnot
      unfold RatQ.lt
      dsimp only
      have hnotle : ¬ (((M : Int) - 1) * (eps.den : Int) ≤ eps.num * (M : Int)) := by
        intro hle
        exact hnot (decide_eq_true hle)
      exact Int.lt_of_not_ge hnotle
    have hnumPos : RatQ.le RatQ.zero (RatQ.sub (RatQ.mul (RatQ.ofNat M) (RatQ.sub RatQ.one eps)) RatQ.one) := by
      rw [RatQ.nonneg_iff]
      unfold RatQ.lt at hlt
      unfold RatQ.sub RatQ.mul RatQ.one RatQ.ofNat
      dsimp only at hlt ⊢
      simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one]
      rw [Int.sub_mul, Int.one_mul] at hlt
      rw [Int.mul_sub, Int.mul_comm (M : Int) eps.num]
      have h1 : eps.num * (M : Int) + (eps.den : Int) < (M : Int) * (eps.den : Int) :=
        (int_lt_sub_iff _ _ _).mp hlt
      have h2 : (eps.den : Int) ≤ (M : Int) * (eps.den : Int) - eps.num * (M : Int) := by
        apply (int_le_sub_iff _ _ _).mpr
        rw [Int.add_comm]
        exact Int.le_of_lt h1
      exact int_sub_nonneg_of_le h2
    have hinv : RatQ.le RatQ.zero ⟨1, M - 1, nat_sub_one_pos_of_ge_two hM⟩ := by
      rw [RatQ.nonneg_iff]; dsimp only; decide
    have hH : RatQ.le RatQ.zero (huffmanLen M kM hM) := by
      rw [RatQ.nonneg_iff]; unfold huffmanLen; dsimp only
      have hkm : (0 : Int) ≤ (kM : Int) * (M : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have hdiff : (0 : Int) ≤ (M : Int) - ((2 ^ kM : Nat) : Int) :=
        int_sub_nonneg_of_le (Int.ofNat_le.mpr hlo)
      exact Int.add_nonneg hkm (Int.mul_nonneg (by decide) hdiff)
    have hdiv : RatQ.le RatQ.zero
        (RatQ.divPos (huffmanLen M kM hM) (RatQ.sub RatQ.one delta) (one_sub_num_pos hdelta)) := by
      rw [RatQ.nonneg_iff]
      unfold RatQ.divPos
      dsimp only
      rw [RatQ.nonneg_iff] at hH
      exact Int.mul_nonneg hH (Int.natCast_nonneg _)
    exact RatQ.mul_nonneg (RatQ.mul_nonneg hnumPos hinv) hdiv

/-- FI1b Theorem: On `[0, 1 - 1/M]`, `N*(M, eps; delta)` is monotonically nonincreasing in `eps`. -/
theorem bec_vlf_monotone_in_eps (M kM : Nat) (hM : M ≥ 2) (hlo : 2 ^ kM ≤ M)
    (eps1 eps2 delta : RatQ) (hdelta : RatQ.lt delta RatQ.one) (hle : RatQ.le eps1 eps2) :
    RatQ.le (becVlfUnclamped M kM hM eps2 delta hdelta) (becVlfUnclamped M kM hM eps1 delta hdelta) := by
  have h1 : RatQ.le (RatQ.sub RatQ.one eps2) (RatQ.sub RatQ.one eps1) := by
    unfold RatQ.le at hle
    unfold RatQ.le RatQ.sub RatQ.one RatQ.ofNat
    dsimp only
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
    rw [Int.sub_mul, Int.sub_mul]
    rw [Int.mul_comm (eps2.den : Int) (eps1.den : Int)]
    have hneg : -(eps2.num * (eps1.den : Int)) ≤ -(eps1.num * (eps2.den : Int)) :=
      Int.neg_le_neg hle
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    exact Int.add_le_add_left hneg ((eps1.den : Int) * (eps2.den : Int))
  have hM0 : RatQ.le RatQ.zero (RatQ.ofNat M) := by
    rw [RatQ.nonneg_iff]; exact Int.natCast_nonneg M
  have h2 := RatQ.mul_le_mul_of_nonneg_left hM0 h1
  have h3 : RatQ.le (RatQ.sub (RatQ.mul (RatQ.ofNat M) (RatQ.sub RatQ.one eps2)) RatQ.one)
      (RatQ.sub (RatQ.mul (RatQ.ofNat M) (RatQ.sub RatQ.one eps1)) RatQ.one) := by
    rw [RatQ.sub_le_iff]
    have sub_add_one : ∀ x : RatQ, RatQ.eqv (RatQ.add (RatQ.sub x RatQ.one) RatQ.one) x := by
      intro x
      unfold RatQ.eqv RatQ.add RatQ.sub RatQ.one RatQ.ofNat
      dsimp only
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
      rw [Int.sub_add_cancel]
    exact RatQ.le_trans h2 (RatQ.le_of_eqv (RatQ.eqv_symm (sub_add_one _)))
  have hinv : RatQ.le RatQ.zero ⟨1, M - 1, nat_sub_one_pos_of_ge_two hM⟩ := by
    rw [RatQ.nonneg_iff]; dsimp only; decide
  have h4 := RatQ.mul_le_mul_of_nonneg_right hinv h3
  have hdiv0 : RatQ.le RatQ.zero
      (RatQ.divPos (huffmanLen M kM hM) (RatQ.sub RatQ.one delta) (one_sub_num_pos hdelta)) := by
    rw [RatQ.nonneg_iff]
    unfold RatQ.divPos huffmanLen; dsimp only
    have hkm : (0 : Int) ≤ (kM : Int) * (M : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hdiff : (0 : Int) ≤ (M : Int) - ((2 ^ kM : Nat) : Int) :=
      int_sub_nonneg_of_le (Int.ofNat_le.mpr hlo)
    exact Int.mul_nonneg (Int.add_nonneg hkm (Int.mul_nonneg (by decide) hdiff)) (Int.natCast_nonneg _)
  exact RatQ.mul_le_mul_of_nonneg_right hdiv0 h4

/-- FI1b Theorem (arXiv:2609.11368 Thm. 1): Second-order VLF coefficient `-C / C1` lies in `[-1, 0)`
    whenever `0 < C <= C1`, and strictly beats Polyanskiy-Poor-Verdu's `-1` whenever `C < C1`. -/
theorem vlf_second_order_coeff_beats_ppv (C C1 : RatQ)
    (hC : RatQ.lt RatQ.zero C) (hC1 : RatQ.lt RatQ.zero C1) (hle : RatQ.le C C1) :
    let coeff := RatQ.neg (RatQ.divPos C C1 ((RatQ.pos_iff C1).mp hC1))
    RatQ.le (RatQ.ofInt (-1)) coeff ∧ RatQ.lt coeff RatQ.zero := by
  dsimp only
  have hCpos : 0 < C.num := (RatQ.pos_iff C).mp hC
  have hC1pos : 0 < C1.num := (RatQ.pos_iff C1).mp hC1
  have htoNat : ((C1.num.toNat : Nat) : Int) = C1.num := Int.toNat_of_nonneg (Int.le_of_lt hC1pos)
  constructor
  · unfold RatQ.le at hle
    unfold RatQ.le RatQ.ofInt RatQ.neg RatQ.divPos
    dsimp only
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one]
    rw [htoNat, Int.neg_mul, Int.one_mul, Int.mul_comm (C.den : Int) C1.num]
    exact Int.neg_le_neg hle
  · unfold RatQ.lt RatQ.neg RatQ.divPos RatQ.zero RatQ.ofNat
    dsimp only
    simp only [Int.natCast_zero, Int.natCast_one, Int.mul_one, Int.zero_mul]
    have hmul : 0 < C.num * (C1.den : Int) := Int.mul_pos hCpos (RatQ.den_pos_int C1)
    have hneg := Int.neg_lt_neg hmul
    rw [Int.neg_zero] at hneg
    exact hneg

theorem vlf_second_order_coeff_strictly_beats_ppv (C C1 : RatQ)
    (hC1 : RatQ.lt RatQ.zero C1) (hlt : RatQ.lt C C1) :
    RatQ.lt (RatQ.ofInt (-1)) (RatQ.neg (RatQ.divPos C C1 ((RatQ.pos_iff C1).mp hC1))) := by
  have hC1pos : 0 < C1.num := (RatQ.pos_iff C1).mp hC1
  have htoNat : ((C1.num.toNat : Nat) : Int) = C1.num := Int.toNat_of_nonneg (Int.le_of_lt hC1pos)
  unfold RatQ.lt at hlt
  unfold RatQ.lt RatQ.ofInt RatQ.neg RatQ.divPos
  dsimp only
  simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one]
  rw [htoNat, Int.neg_mul, Int.one_mul, Int.mul_comm (C.den : Int) C1.num]
  exact Int.neg_lt_neg hlt

/-! ### Executable Pillar-1 Certificate Verifier & Soundness -/

structure MetaVLFCert where
  P : List RatQ
  Q : List RatQ
  M : Nat
  kM : Nat
  eps : RatQ
  delta : RatQ
  gamma : RatQ
  C : RatQ
  C1 : RatQ

def verifyMetaVLF (cert : MetaVLFCert) : Bool :=
  decide (cert.P.length = cert.Q.length) &&
  decide (cert.P.length > 0) &&
  RatQ.leB RatQ.zero cert.gamma &&
  decide (cert.M ≥ 2) &&
  decide (2 ^ cert.kM ≤ cert.M) &&
  decide (cert.M < 2 ^ (cert.kM + 1)) &&
  RatQ.leB RatQ.zero cert.eps &&
  RatQ.leB cert.eps RatQ.one &&
  RatQ.leB RatQ.zero cert.delta &&
  RatQ.ltB cert.delta RatQ.one &&
  RatQ.ltB RatQ.zero cert.C &&
  RatQ.ltB RatQ.zero cert.C1 &&
  RatQ.leB cert.C cert.C1 &&
  RatQ.leB (RatQ.mul (RatQ.ofNat cert.M) (betaDual cert.gamma (RatQ.sub RatQ.one cert.eps) cert.P cert.Q)) RatQ.one

/-- Soundness of `verifyMetaVLF`: returning `true` guarantees meta-converse feasibility,
    valid Huffman bounds `k_M <= l_H(M) < k_M + 1`, nonnegative `N* >= 0`, and `-1 <= -C/C1 < 0`. -/
theorem verifyMetaVLF_sound (cert : MetaVLFCert) (hok : verifyMetaVLF cert = true) :
    ∃ (hM : cert.M ≥ 2) (hdelta : RatQ.lt cert.delta RatQ.one) (hC1 : RatQ.lt RatQ.zero cert.C1),
      RatQ.le (RatQ.mul (RatQ.ofNat cert.M) (betaDual cert.gamma (RatQ.sub RatQ.one cert.eps) cert.P cert.Q)) RatQ.one ∧
      RatQ.le (RatQ.ofNat cert.kM) (huffmanLen cert.M cert.kM hM) ∧
      RatQ.lt (huffmanLen cert.M cert.kM hM) (RatQ.ofNat (cert.kM + 1)) ∧
      RatQ.le RatQ.zero (becVlfOptimalTime cert.M cert.kM hM cert.eps cert.delta hdelta) ∧
      RatQ.le (RatQ.ofInt (-1)) (RatQ.neg (RatQ.divPos cert.C cert.C1 ((RatQ.pos_iff cert.C1).mp hC1))) := by
  unfold verifyMetaVLF at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, RatQ.leB_iff, RatQ.ltB_iff] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hM⟩, hlo⟩, hhi⟩, _⟩, _⟩, _⟩, hdelta⟩, hC⟩, hC1⟩, hCC1⟩, hMeta⟩
  have hH := huffman_prefix_len_bounds cert.M cert.kM hM hlo hhi
  have hN := bec_vlf_optimal_time_nonneg cert.M cert.kM hM hlo cert.eps cert.delta hdelta
  have hV := vlf_second_order_coeff_beats_ppv cert.C cert.C1 hC hC1 hCC1
  exact ⟨hM, hdelta, hC1, hMeta, hH.1, hH.2, hN, hV.1⟩

/-! ### Constructive Refutations BUG1a & BUG1b -/

def bug1a_P : List RatQ := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩]
def bug1a_Q : List RatQ := [⟨1, 4, by decide⟩, ⟨3, 4, by decide⟩]
def bug1a_alpha : RatQ := ⟨3, 4, by decide⟩

/-- BUG1a Refutation: claiming `M = 4, eps = 1/4` on `P = (1/2, 1/2), Q = (1/4, 3/4)` fails
    because dual witness `gamma = 1` certifies `betaDual = 1/2`, so `M * betaDual = 2 > 1`. -/
theorem bug1a_meta_converse_refutation :
    RatQ.eqv (betaDual RatQ.one bug1a_alpha bug1a_P bug1a_Q) ⟨1, 2, by decide⟩ ∧
    RatQ.lt RatQ.one (RatQ.mul (RatQ.ofNat 4) (betaDual RatQ.one bug1a_alpha bug1a_P bug1a_Q)) := by
  constructor <;> decide

/-- BUG1a Operational Consequence: NO randomized test `T ∈ [0,1]^2` achieves `∑ P_i T_i >= 3/4`
    and `∑ Q_i T_i <= 1/4` simultaneously. -/
theorem bug1a_no_feasible_test (T : List RatQ) (hTlen : T.length = 2)
    (hT : ∀ t ∈ T, RatQ.le RatQ.zero t ∧ RatQ.le t RatQ.one)
    (hPow : RatQ.le bug1a_alpha (sumRatQ (zipMul bug1a_P T))) :
    ¬ RatQ.le (sumRatQ (zipMul bug1a_Q T)) ⟨1, 4, by decide⟩ := by
  intro hQ
  have hPT : bug1a_P.length = T.length := hTlen.symm
  have hDual := meta_converse_canonical_dual_sound bug1a_P bug1a_Q T bug1a_alpha RatQ.one
    rfl hPT (by decide) hT hPow
  have hBound := meta_converse_codebook_bound 4 (by decide)
    (betaDual RatQ.one bug1a_alpha bug1a_P bug1a_Q) (sumRatQ (zipMul bug1a_Q T)) hDual hQ
  have hGt := bug1a_meta_converse_refutation.2
  have hContr := RatQ.lt_of_lt_of_le hGt hBound
  exact Int.lt_irrefl _ hContr

/-- BUG1b Refutation: at `M = 3, k_M = 1, delta = 1/2`, `l_H(3) = 5/3 > 1` (naive `k_M = 1` underestimates
    `N*(3, 0; 1/2) = 10/3` as `2`), and unclamped `eps = 3/4 > 2/3` yields negative `-5/12 < 0`
    while the exact clamped `N*` equals `0`. -/
theorem bug1b_bec_vlf_refutation :
    RatQ.eqv (huffmanLen 3 1 (by decide)) ⟨5, 3, by decide⟩ ∧
    RatQ.eqv (becVlfUnclamped 3 1 (by decide) RatQ.zero ⟨1, 2, by decide⟩ (by decide)) ⟨10, 3, by decide⟩ ∧
    RatQ.eqv (becVlfUnclamped 3 1 (by decide) ⟨3, 4, by decide⟩ ⟨1, 2, by decide⟩ (by decide)) ⟨-5, 12, by decide⟩ ∧
    RatQ.lt (becVlfUnclamped 3 1 (by decide) ⟨3, 4, by decide⟩ ⟨1, 2, by decide⟩ (by decide)) RatQ.zero ∧
    RatQ.eqv (becVlfOptimalTime 3 1 (by decide) ⟨3, 4, by decide⟩ ⟨1, 2, by decide⟩ (by decide)) RatQ.zero := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end FiniteInfoCert.MetaVLF
