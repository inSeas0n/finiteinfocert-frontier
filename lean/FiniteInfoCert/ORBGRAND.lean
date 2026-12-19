/-
  FiniteInfoCert/ORBGRAND.lean
  Pillar 2 (FI2a & FI2b, arXiv:2603.07526):
  - Exact finite-n U-statistic decomposition D = (1/n^2) sum E_i + ((n-1)/n) U_n
    for arbitrary blocklength n >= 2, metric range [0, (n+1)/(2n)], |D - ((n-1)/n)U_n| <= 1/n,
    and ORB-RCU monotonicity.
  - Strict metric expectation barrier 0 < mu < 1/4 for arbitrary quantile count m >= 1
    and Chebyshev sum tightening mu <= (1/2) * p_bar.
  - Constructive Refutations BUG2a & BUG2b.
  Pure-Init Lean 4.37.0 (zero Mathlib, zero Classical.choice).
-/

import FiniteInfoCert.RatQ

namespace FiniteInfoCert.ORBGRAND

open FiniteInfoCert

/-! ### FI2a: Exact Finite-n U-Statistic Decomposition & ORB-RCU Monotonicity -/

/-- Strict rank `R(lam) = 1 + |{y ∈ lambdas : y < lam}|`. -/
def rankIn (lambdas : List Int) (x : Int) : Nat :=
  1 + (lambdas.filter (fun y => decide (y < x))).length

/-- Sum of `rankIn allLambdas lam * e` over a suffix `sub` of pairs `(lam, e)`. -/
def weightedRankSumAux (allLambdas : List Int) : List (Int × Nat) → Nat
  | [] => 0
  | (lam, e) :: rest => rankIn allLambdas lam * e + weightedRankSumAux allLambdas rest

/-- Total unnormalized logistic weight `sum_i R_i E_i`. -/
def weightedRankSum (pairs : List (Int × Nat)) : Nat :=
  weightedRankSumAux (pairs.map Prod.fst) pairs

/-- Diagonal error count `sum_i E_i`. -/
def diagSum : List (Int × Nat) → Nat
  | [] => 0
  | (_, e) :: rest => e + diagSum rest

/-- Twice the symmetric U-statistic kernel: `2 * h(Z_i, Z_j) = 1{lam_j < lam_i} E_i + 1{lam_i < lam_j} E_j`. -/
def pairKernel2 (a b : Int × Nat) : Nat :=
  (if b.1 < a.1 then a.2 else 0) + (if a.1 < b.1 then b.2 else 0)

def pairKernel2Against (a : Int × Nat) : List (Int × Nat) → Nat
  | [] => 0
  | b :: bs => pairKernel2 a b + pairKernel2Against a bs

/-- Sum over all unordered pairs `i < j` of `2 * h(Z_i, Z_j)`. -/
def unorderedPairSum : List (Int × Nat) → Nat
  | [] => 0
  | a :: rest => pairKernel2Against a rest + unorderedPairSum rest

private theorem filter_cons_lt (x0 x : Int) (xs : List Int) :
    ((x0 :: xs).filter (fun y => decide (y < x))).length
      = (if x0 < x then 1 else 0) + (xs.filter (fun y => decide (y < x))).length := by
  simp only [List.filter_cons]
  by_cases h : x0 < x
  · simp only [h, decide_eq_true, ↓reduceIte, List.length_cons]
    exact Nat.add_comm _ 1
  · rw [decide_eq_false h]
    simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

private theorem weightedRankSumAux_cons (x0 : Int) (xs : List Int) :
    ∀ (sub : List (Int × Nat)),
      weightedRankSumAux (x0 :: xs) sub
        = weightedRankSumAux xs sub +
          sub.foldr (fun q acc => (if x0 < q.1 then q.2 else 0) + acc) 0
  | [] => rfl
  | (lam, e) :: rest => by
    simp only [weightedRankSumAux, List.foldr, rankIn, filter_cons_lt]
    rw [weightedRankSumAux_cons x0 xs rest]
    by_cases h : x0 < lam
    · simp only [h, ↓reduceIte]
      rw [Nat.add_left_comm 1 1 _, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      simp only [Nat.add_assoc, Nat.add_left_comm]
    · simp only [h, ↓reduceIte, Nat.zero_add, Nat.add_assoc]

private theorem filter_map_fst_mul (a : Int × Nat) :
    ∀ (rest : List (Int × Nat)),
      ((rest.map Prod.fst).filter (fun y => decide (y < a.1))).length * a.2 +
      rest.foldr (fun q acc => (if a.1 < q.1 then q.2 else 0) + acc) 0
        = pairKernel2Against a rest
  | [] => by
    simp only [List.map, List.filter, List.length, List.foldr, pairKernel2Against, Nat.zero_mul, Nat.add_zero]
  | b :: bs => by
    simp only [List.map, List.foldr, pairKernel2Against, pairKernel2, filter_cons_lt]
    have ih := filter_map_fst_mul a bs
    rw [Nat.add_mul]
    by_cases h : b.1 < a.1
    · simp only [h, ↓reduceIte, Nat.one_mul, ← ih, Nat.add_assoc, Nat.add_left_comm]
    · simp only [h, ↓reduceIte, Nat.zero_mul, Nat.zero_add, ← ih, Nat.add_left_comm]

/-- Exact combinatorial identity (arbitrary `n`): `sum_i R_i E_i = sum_i E_i + sum_{i < j} 2 h(Z_i, Z_j)`. -/
theorem weightedRankSum_exact_nat : ∀ (pairs : List (Int × Nat)),
    weightedRankSum pairs = diagSum pairs + unorderedPairSum pairs
  | [] => rfl
  | (lam, e) :: rest => by
    unfold weightedRankSum
    simp only [List.map, weightedRankSumAux, diagSum, unorderedPairSum]
    rw [weightedRankSumAux_cons lam (rest.map Prod.fst) rest]
    have hself : rankIn (lam :: rest.map Prod.fst) lam
        = 1 + ((rest.map Prod.fst).filter (fun y => decide (y < lam))).length := by
      unfold rankIn
      rw [filter_cons_lt]
      simp only [Int.lt_irrefl, ↓reduceIte, Nat.zero_add]
    rw [hself, Nat.add_mul, Nat.one_mul]
    have ih := weightedRankSum_exact_nat rest
    unfold weightedRankSum at ih
    have hpair := filter_map_fst_mul (lam, e) rest
    dsimp only at hpair
    rw [ih, ← hpair]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Normalized ORBGRAND decoding metric `D = (1 / n^2) sum_i R_i E_i`. -/
def metricD (pairs : List (Int × Nat)) (hn : pairs.length ≥ 2) : RatQ :=
  ⟨(weightedRankSum pairs : Int), pairs.length * pairs.length,
    Nat.mul_pos (nat_pos_of_ge_two hn) (nat_pos_of_ge_two hn)⟩

/-- Deterministic `O(n^{-1})` diagonal term `(1 / n^2) sum_i E_i`. -/
def diagTerm (pairs : List (Int × Nat)) (hn : pairs.length ≥ 2) : RatQ :=
  ⟨(diagSum pairs : Int), pairs.length * pairs.length,
    Nat.mul_pos (nat_pos_of_ge_two hn) (nat_pos_of_ge_two hn)⟩

/-- Second-order U-statistic `U_n = (1 / C(n,2)) sum_{i < j} h(Z_i, Z_j) = (sum 2h) / (n*(n-1))`. -/
def uStat (pairs : List (Int × Nat)) (hn : pairs.length ≥ 2) : RatQ :=
  ⟨(unorderedPairSum pairs : Int), pairs.length * (pairs.length - 1),
    Nat.mul_pos (nat_pos_of_ge_two hn) (nat_sub_one_pos_of_ge_two hn)⟩

/-- U-statistic weight `(n - 1) / n`. -/
def uStatScale (n : Nat) (hn : n ≥ 2) : RatQ :=
  ⟨((n - 1 : Nat) : Int), n, nat_pos_of_ge_two hn⟩

/-- FI2a Main Theorem (arXiv:2603.07526 Sec. III): For arbitrary blocklength `n >= 2`,
    `D(x, y) = (1 / n^2) sum_i E_i + ((n - 1) / n) * U_n` identically in exact `RatQ`. -/
theorem orbgrand_u_stat_exact_decomp_arbitrary_n (pairs : List (Int × Nat)) (hn : pairs.length ≥ 2) :
    RatQ.eqv (metricD pairs hn)
      (RatQ.add (diagTerm pairs hn) (RatQ.mul (uStatScale pairs.length hn) (uStat pairs hn))) := by
  have hnat := weightedRankSum_exact_nat pairs
  unfold RatQ.eqv metricD diagTerm uStatScale uStat RatQ.add RatQ.mul
  dsimp only
  rw [hnat]
  simp only [Int.natCast_add, Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 : (diagSum pairs : Int) * ((pairs.length : Int) * (pairs.length : Int) * ((pairs.length : Int) * ((pairs.length : Int) * ((pairs.length - 1 : Nat) : Int))))
      = (diagSum pairs : Int) * ((pairs.length : Int) * ((pairs.length : Int) * ((pairs.length - 1 : Nat) : Int))) * ((pairs.length : Int) * (pairs.length : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have t2 : (unorderedPairSum pairs : Int) * ((pairs.length : Int) * (pairs.length : Int) * ((pairs.length : Int) * ((pairs.length : Int) * ((pairs.length - 1 : Nat) : Int))))
      = ((pairs.length - 1 : Nat) : Int) * (unorderedPairSum pairs : Int) * ((pairs.length : Int) * (pairs.length : Int)) * ((pairs.length : Int) * (pairs.length : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [t1, t2]

private theorem diagSum_le_len : ∀ (pairs : List (Int × Nat)),
    (∀ p ∈ pairs, p.2 ≤ 1) → diagSum pairs ≤ pairs.length
  | [], _ => Nat.le_refl 0
  | p :: ps, h => by
    simp only [diagSum, List.length_cons]
    have hp : p.2 ≤ 1 := h p (List.Mem.head _)
    have hps := diagSum_le_len ps (fun q hq => h q (List.Mem.tail _ hq))
    rw [Nat.add_comm ps.length 1]
    exact Nat.add_le_add hp hps

private theorem pairKernel2_le_one (a b : Int × Nat) (ha : a.2 ≤ 1) (hb : b.2 ≤ 1) :
    pairKernel2 a b ≤ 1 := by
  unfold pairKernel2
  by_cases h1 : b.1 < a.1
  · have h2 : ¬ (a.1 < b.1) := fun hba => Int.lt_irrefl b.1 (Int.lt_trans h1 hba)
    simp only [h1, h2, ↓reduceIte, Nat.add_zero]
    exact ha
  · simp only [h1, ↓reduceIte, Nat.zero_add]
    by_cases h2 : a.1 < b.1
    · simp only [h2, ↓reduceIte]; exact hb
    · simp only [h2, ↓reduceIte]; exact Nat.zero_le 1

private theorem pairKernel2Against_le_len (a : Int × Nat) (ha : a.2 ≤ 1) :
    ∀ (rest : List (Int × Nat)), (∀ q ∈ rest, q.2 ≤ 1) → pairKernel2Against a rest ≤ rest.length
  | [], _ => Nat.le_refl 0
  | b :: bs, h => by
    simp only [pairKernel2Against, List.length_cons]
    have hb := pairKernel2_le_one a b ha (h b (List.Mem.head _))
    have hbs := pairKernel2Against_le_len a ha bs (fun q hq => h q (List.Mem.tail _ hq))
    rw [Nat.add_comm bs.length 1]
    exact Nat.add_le_add hb hbs

private theorem unorderedPairSum_two_le : ∀ (pairs : List (Int × Nat)),
    (∀ p ∈ pairs, p.2 ≤ 1) → 2 * unorderedPairSum pairs ≤ pairs.length * (pairs.length - 1)
  | [], _ => Nat.le_refl 0
  | a :: rest, h => by
    simp only [unorderedPairSum, List.length_cons]
    have ha : a.2 ≤ 1 := h a (List.Mem.head _)
    have hrest : ∀ q ∈ rest, q.2 ≤ 1 := fun q hq => h q (List.Mem.tail _ hq)
    have h1 := pairKernel2Against_le_len a ha rest hrest
    have ih := unorderedPairSum_two_le rest hrest
    have hmul : (rest.length + 1) * (rest.length + 1 - 1) = 2 * rest.length + rest.length * (rest.length - 1) := by
      simp only [Nat.add_sub_cancel]
      cases hlen : rest.length with
      | zero => rfl
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ, Nat.two_mul]
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    rw [hmul, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h1) ih

/-- FI2a Metric Range Theorem: For binary errors `E_i ∈ {0, 1}` and arbitrary `n >= 2`,
    `0 <= D <= (n + 1) / (2 n)`. -/
theorem orbgrand_metric_bounds_arbitrary_n (pairs : List (Int × Nat)) (hn : pairs.length ≥ 2)
    (hbin : ∀ p ∈ pairs, p.2 ≤ 1) :
    RatQ.le RatQ.zero (metricD pairs hn) ∧
    RatQ.le (metricD pairs hn) ⟨((pairs.length + 1 : Nat) : Int), 2 * pairs.length,
      Nat.mul_pos (by decide) (nat_pos_of_ge_two hn)⟩ := by
  constructor
  · rw [RatQ.nonneg_iff]; unfold metricD; dsimp only; exact Int.natCast_nonneg _
  · have hnat := weightedRankSum_exact_nat pairs
    have hd := diagSum_le_len pairs hbin
    have hu := unorderedPairSum_two_le pairs hbin
    have h2w : 2 * weightedRankSum pairs ≤ pairs.length * (pairs.length + 1) := by
      have hnm : pairs.length * (pairs.length + 1) = 2 * pairs.length + pairs.length * (pairs.length - 1) := by
        cases hne : pairs.length with
        | zero => rfl
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_succ, Nat.two_mul]
          simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      rw [hnat, Nat.mul_add, hnm]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2 hd) hu
    unfold RatQ.le metricD
    dsimp only
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    have hcast : ((2 * weightedRankSum pairs : Nat) : Int) ≤ ((pairs.length * (pairs.length + 1) : Nat) : Int) :=
      Int.ofNat_le.mpr h2w
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hcast
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2] at hcast ⊢
    have hmul := Int.mul_le_mul_of_nonneg_right hcast (Int.natCast_nonneg pairs.length)
    have eL : (weightedRankSum pairs : Int) * ((2 : Int) * (pairs.length : Int))
        = (2 : Int) * (weightedRankSum pairs : Int) * (pairs.length : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have eR : ((pairs.length : Int) + 1) * ((pairs.length : Int) * (pairs.length : Int))
        = (pairs.length : Int) * ((pairs.length : Int) + 1) * (pairs.length : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [eL, eR]
    exact hmul

/-- FI2a Diagonal Gap Bound: `0 <= D - ((n - 1)/n) U_n <= 1 / n` for all binary errors and `n >= 2`. -/
theorem orbgrand_diag_gap_le_inv_n (pairs : List (Int × Nat)) (hn : pairs.length ≥ 2)
    (hbin : ∀ p ∈ pairs, p.2 ≤ 1) :
    RatQ.le RatQ.zero (diagTerm pairs hn) ∧
    RatQ.le (diagTerm pairs hn) ⟨1, pairs.length, nat_pos_of_ge_two hn⟩ := by
  constructor
  · rw [RatQ.nonneg_iff]; unfold diagTerm; dsimp only; exact Int.natCast_nonneg _
  · have hd := diagSum_le_len pairs hbin
    unfold RatQ.le diagTerm; dsimp only
    simp only [Int.natCast_mul, Int.one_mul]
    have hcast : (diagSum pairs : Int) ≤ (pairs.length : Int) := Int.ofNat_le.mpr hd
    exact Int.mul_le_mul_of_nonneg_right hcast (Int.natCast_nonneg pairs.length)

/-- ORB-RCU pointwise integrand `min(1, (M - 1) * p_comp)`. -/
def orbRcuTerm (M : Nat) (pComp : RatQ) : RatQ :=
  RatQ.minOne (RatQ.mul (RatQ.ofNat (M - 1)) pComp)

/-- FI2a ORB-RCU Monotonicity in codebook size `M` and range `[0, 1]`. -/
theorem orb_rcu_monotone_in_M (M1 M2 : Nat) (pComp : RatQ)
    (hM : M1 ≤ M2) (hp : RatQ.le RatQ.zero pComp) :
    RatQ.le RatQ.zero (orbRcuTerm M1 pComp) ∧
    RatQ.le (orbRcuTerm M1 pComp) (orbRcuTerm M2 pComp) ∧
    RatQ.le (orbRcuTerm M2 pComp) RatQ.one := by
  unfold orbRcuTerm
  have h1 : RatQ.le RatQ.zero (RatQ.mul (RatQ.ofNat (M1 - 1)) pComp) :=
    RatQ.mul_nonneg (by rw [RatQ.nonneg_iff]; exact Int.natCast_nonneg _) hp
  have hMle : RatQ.le (RatQ.ofNat (M1 - 1)) (RatQ.ofNat (M2 - 1)) := by
    unfold RatQ.le RatQ.ofNat; dsimp only
    simp only [Int.natCast_one, Int.mul_one]
    exact Int.ofNat_le.mpr (Nat.sub_le_sub_right hM 1)
  have h2 := RatQ.mul_le_mul_of_nonneg_right hp hMle
  exact ⟨RatQ.minOne_nonneg h1, RatQ.minOne_mono h2, RatQ.minOne_le_one _⟩

/-- FI2a ORB-RCU Monotonicity in comparison tail probability `p_comp`. -/
theorem orb_rcu_monotone_in_pcomp (M : Nat) (p1 p2 : RatQ) (hle : RatQ.le p1 p2) :
    RatQ.le (orbRcuTerm M p1) (orbRcuTerm M p2) := by
  unfold orbRcuTerm
  have hM0 : RatQ.le RatQ.zero (RatQ.ofNat (M - 1)) := by
    rw [RatQ.nonneg_iff]; exact Int.natCast_nonneg _
  exact RatQ.minOne_mono (RatQ.mul_le_mul_of_nonneg_left hM0 hle)

/-! ### FI2b: Strict Expectation Barrier `0 < mu < 1/4` & Chebyshev Tightening -/

/-- Mean metric expectation `mu = (1/m) * sum_{k=1}^m u_k * p_k`. -/
def metricExpectation (u p : List RatQ) (hm : u.length > 0) : RatQ :=
  RatQ.mul ⟨1, u.length, hm⟩ (sumRatQ (List.zipWith RatQ.mul u p))

private theorem sum_zipMul_bounds :
    ∀ (u p : List RatQ),
      u.length = p.length →
      u.length > 0 →
      (∀ x ∈ u, RatQ.lt RatQ.zero x) →
      (∀ y ∈ p, RatQ.lt RatQ.zero y ∧ RatQ.lt y ⟨1, 2, by decide⟩) →
      RatQ.lt RatQ.zero (sumRatQ (List.zipWith RatQ.mul u p)) ∧
      RatQ.lt (sumRatQ (List.zipWith RatQ.mul u p)) (RatQ.mul ⟨1, 2, by decide⟩ (sumRatQ u))
  | [], _, _, hpos, _, _ => absurd hpos (Nat.not_lt_zero 0)
  | x :: xs, ys, hlen, _, hu, hp => by
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      have hx : RatQ.lt RatQ.zero x := hu x (List.Mem.head _)
      have hy := hp y (List.Mem.head _)
      have hxy0 : RatQ.lt RatQ.zero (RatQ.mul x y) := RatQ.mul_pos hx hy.1
      cases xs with
      | nil =>
        cases ys with
        | cons _ _ => cases hlen
        | nil =>
          have hxy2 : RatQ.lt (RatQ.mul x y) (RatQ.mul x ⟨1, 2, by decide⟩) :=
            RatQ.mul_lt_mul_of_pos_left hx hy.2
          have hsum1 : RatQ.eqv (sumRatQ [RatQ.mul x y]) (RatQ.mul x y) := by
            simp only [sumRatQ, RatQ.eqv, RatQ.add, RatQ.zero, RatQ.ofNat,
              Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.zero_mul, Int.add_zero]
          have hsum2 : RatQ.eqv (RatQ.mul x ⟨1, 2, by decide⟩) (RatQ.mul ⟨1, 2, by decide⟩ (sumRatQ [x])) := by
            simp only [sumRatQ, RatQ.eqv, RatQ.mul, RatQ.add, RatQ.zero, RatQ.ofNat,
              Int.natCast_mul, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.one_mul, Int.zero_mul, Int.add_zero]
            rw [Int.mul_comm ((2 : Nat) : Int) (x.den : Int)]
          simp only [List.zipWith]
          constructor
          · exact RatQ.lt_of_lt_of_le hxy0 (RatQ.le_of_eqv (RatQ.eqv_symm hsum1))
          · exact RatQ.lt_of_le_of_lt (RatQ.le_of_eqv hsum1)
              (RatQ.lt_of_lt_of_le hxy2 (RatQ.le_of_eqv hsum2))
      | cons x2 xs =>
        cases ys with
        | nil => cases hlen
        | cons y2 ys =>
          have hlen' : (x2 :: xs).length = (y2 :: ys).length := Nat.succ.inj hlen
          have ih := sum_zipMul_bounds (x2 :: xs) (y2 :: ys) hlen' (Nat.zero_lt_succ _)
            (fun a ha => hu a (List.Mem.tail _ ha)) (fun b hb => hp b (List.Mem.tail _ hb))
          have hxy2 : RatQ.lt (RatQ.mul x y) (RatQ.mul ⟨1, 2, by decide⟩ x) := by
            have h1 := RatQ.mul_lt_mul_of_pos_left hx hy.2
            have hc : RatQ.eqv (RatQ.mul x ⟨1, 2, by decide⟩) (RatQ.mul ⟨1, 2, by decide⟩ x) := by
              unfold RatQ.eqv RatQ.mul; simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            exact RatQ.lt_of_lt_of_le h1 (RatQ.le_of_eqv hc)
          simp only [List.zipWith, sumRatQ]
          constructor
          · have hz : RatQ.eqv RatQ.zero (RatQ.add RatQ.zero RatQ.zero) := by decide
            exact RatQ.lt_of_le_of_lt (RatQ.le_of_eqv hz) (RatQ.add_lt_add hxy0 ih.1)
          · have hadd := RatQ.add_lt_add hxy2 ih.2
            have hdist := RatQ.mul_add_eqv ⟨1, 2, by decide⟩ x (sumRatQ (x2 :: xs))
            exact RatQ.lt_of_lt_of_le hadd (RatQ.le_of_eqv (RatQ.eqv_symm hdist))

/-- FI2b Main Theorem (arXiv:2603.07526 Lem. 1): For arbitrary `m >= 1` reliability quantiles `u_k > 0`
    with mean `1/2` (`sum u = m / 2`) and calibrated error probabilities `0 < p_k < 1/2`,
    `0 < mu < 1/4` strictly. -/
theorem orbgrand_mu_strict_lt_quarter_arbitrary_m
    (u p : List RatQ) (hlen : u.length = p.length) (hm : u.length > 0)
    (huPos : ∀ x ∈ u, RatQ.lt RatQ.zero x)
    (huMean : RatQ.eqv (sumRatQ u) ⟨(u.length : Int), 2, by decide⟩)
    (hpCalib : ∀ y ∈ p, RatQ.lt RatQ.zero y ∧ RatQ.lt y ⟨1, 2, by decide⟩) :
    RatQ.lt RatQ.zero (metricExpectation u p hm) ∧
    RatQ.lt (metricExpectation u p hm) ⟨1, 4, by decide⟩ := by
  have hb := sum_zipMul_bounds u p hlen hm huPos hpCalib
  have hinvPos : RatQ.lt RatQ.zero ⟨1, u.length, hm⟩ := by
    rw [RatQ.pos_iff]; dsimp only; decide
  unfold metricExpectation
  constructor
  · exact RatQ.mul_pos hinvPos hb.1
  · have h1 := RatQ.mul_lt_mul_of_pos_left hinvPos hb.2
    have hTarget : RatQ.eqv (RatQ.mul ⟨1, u.length, hm⟩ (RatQ.mul ⟨1, 2, by decide⟩ (sumRatQ u)))
        ⟨1, 4, by decide⟩ := by
      unfold RatQ.eqv at huMean
      dsimp only at huMean
      unfold RatQ.eqv RatQ.mul
      dsimp only
      simp only [Int.natCast_mul, Int.one_mul]
      have h2 : ((2 : Nat) : Int) = 2 := rfl
      have h4 : ((4 : Nat) : Int) = 4 := rfl
      have h22 : (4 : Int) = (2 : Int) * (2 : Int) := rfl
      rw [h2] at huMean ⊢
      rw [h4, h22]
      calc
        (sumRatQ u).num * ((2 : Int) * (2 : Int)) = ((sumRatQ u).num * (2 : Int)) * (2 : Int) :=
          (Int.mul_assoc _ _ _).symm
        _ = ((u.length : Int) * ((sumRatQ u).den : Int)) * (2 : Int) := by rw [huMean]
        _ = (u.length : Int) * ((2 : Int) * ((sumRatQ u).den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    exact RatQ.lt_of_lt_of_le h1 (RatQ.le_of_eqv hTarget)

/-- FI2b Chebyshev Tightening (cleared-denominator): for reliability-ordered quantiles
    (`u` nondecreasing, `p` nonincreasing), `m * dotInt u p <= sumInt u * sumInt p`,
    tightening `mu <= (1/2) * p_bar`. -/
theorem orbgrand_chebyshev_tightening (u p : List Int) (hlen : u.length = p.length)
    (hu : NondecreasingInt u) (hp : NonincreasingInt p) :
    (u.length : Int) * dotInt u p ≤ sumInt u * sumInt p :=
  chebyshev_sum_opp_mono_int u p hlen hu hp

/-! ### Executable Pillar-2 Certificate Verifier & Soundness -/

structure ORBGRANDCert where
  pairs : List (Int × Nat)
  M : Nat
  pComp : RatQ
  u : List RatQ
  p : List RatQ

def verifyORBGRAND (cert : ORBGRANDCert) : Bool :=
  decide (cert.pairs.length ≥ 2) &&
  cert.pairs.all (fun q => decide (q.2 ≤ 1)) &&
  decide (cert.M ≥ 1) &&
  RatQ.leB RatQ.zero cert.pComp &&
  RatQ.leB cert.pComp RatQ.one &&
  decide (cert.u.length = cert.p.length) &&
  decide (cert.u.length > 0) &&
  cert.u.all (fun x => RatQ.ltB RatQ.zero x) &&
  RatQ.eqvB (sumRatQ cert.u) ⟨(cert.u.length : Int), 2, by decide⟩ &&
  cert.p.all (fun y => RatQ.ltB RatQ.zero y && RatQ.ltB y ⟨1, 2, by decide⟩)

theorem verifyORBGRAND_sound (cert : ORBGRANDCert) (hok : verifyORBGRAND cert = true) :
    ∃ (hn : cert.pairs.length ≥ 2) (hm : cert.u.length > 0),
      RatQ.eqv (metricD cert.pairs hn)
        (RatQ.add (diagTerm cert.pairs hn) (RatQ.mul (uStatScale cert.pairs.length hn) (uStat cert.pairs hn))) ∧
      RatQ.le (metricD cert.pairs hn) ⟨((cert.pairs.length + 1 : Nat) : Int), 2 * cert.pairs.length,
        Nat.mul_pos (by decide) (nat_pos_of_ge_two hn)⟩ ∧
      RatQ.le (diagTerm cert.pairs hn) ⟨1, cert.pairs.length, nat_pos_of_ge_two hn⟩ ∧
      RatQ.lt RatQ.zero (metricExpectation cert.u cert.p hm) ∧
      RatQ.lt (metricExpectation cert.u cert.p hm) ⟨1, 4, by decide⟩ := by
  unfold verifyORBGRAND at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    RatQ.leB_iff, RatQ.ltB_iff, RatQ.eqvB_iff] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hbin⟩, _⟩, _⟩, _⟩, hupLen⟩, hm⟩, huPos⟩, huMean⟩, hpCal⟩
  have hdec := orbgrand_u_stat_exact_decomp_arbitrary_n cert.pairs hn
  have hbd := orbgrand_metric_bounds_arbitrary_n cert.pairs hn hbin
  have hdg := orbgrand_diag_gap_le_inv_n cert.pairs hn hbin
  have hmu := orbgrand_mu_strict_lt_quarter_arbitrary_m cert.u cert.p hupLen hm huPos huMean hpCal
  exact ⟨hn, hm, hdec, hbd.2, hdg.2, hmu.1, hmu.2⟩

/-! ### Constructive Refutations BUG2a & BUG2b -/

def bug2a_pairs : List (Int × Nat) := [(1, 1), (2, 0), (3, 0), (4, 0)]
def bug2b_u : List RatQ := [⟨1, 8, by decide⟩, ⟨3, 8, by decide⟩, ⟨5, 8, by decide⟩, ⟨7, 8, by decide⟩]
def bug2b_p : List RatQ := [⟨3, 5, by decide⟩, ⟨3, 5, by decide⟩, ⟨3, 5, by decide⟩, ⟨3, 5, by decide⟩]

/-- BUG2a Refutation: at `n = 4, E = (1, 0, 0, 0)`, dropping the `O(n^{-1})` diagonal yields
    `U_4 = 0` whereas true `D = 1/16 > 0`, refuting `D = ((n-1)/n) * U_n`. -/
theorem bug2a_dropped_diagonal_refutation :
    RatQ.eqv (uStat bug2a_pairs (by decide)) RatQ.zero ∧
    RatQ.eqv (metricD bug2a_pairs (by decide)) ⟨1, 16, by decide⟩ ∧
    ¬ RatQ.eqv (metricD bug2a_pairs (by decide))
        (RatQ.mul (uStatScale 4 (by decide)) (uStat bug2a_pairs (by decide))) := by
  refine ⟨by decide, by decide, by decide⟩

/-- BUG2b Refutation: miscalibrated LLR `p_k = 3/5 > 1/2` on midpoint quantiles `(1/8, 3/8, 5/8, 7/8)`
    yields `mu = 3/10 > 1/4`, violating Lemma 1 (`0 < mu < 1/4`). -/
theorem bug2b_miscalibrated_llr_refutation :
    RatQ.eqv (sumRatQ bug2b_u) ⟨4, 2, by decide⟩ ∧
    RatQ.eqv (metricExpectation bug2b_u bug2b_p (by decide)) ⟨3, 10, by decide⟩ ∧
    RatQ.lt ⟨1, 4, by decide⟩ (metricExpectation bug2b_u bug2b_p (by decide)) := by
  refine ⟨by decide, by decide, by decide⟩

end FiniteInfoCert.ORBGRAND
