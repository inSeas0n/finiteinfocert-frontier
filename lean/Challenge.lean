import FiniteInfoCert

/-!
  Palomar-Verified Challenge Module for `FiniteInfoCert v1.0.0` (Lean 4.37.0, Pure-Init).
  Restates all headline theorems across Pillars FI1..FI5, BUG1a..BUG5b constructive
  refutations, and the compositional 5-pillar pipeline soundness gate with transparent
  proof terms and strict axiom guards (`<= {propext, Quot.sound}`, ZERO `Classical.choice`).
-/

open FiniteInfoCert

/-! ### Pillar 1: Finite-Blocklength Meta-Converse & BEC VLF Stopping (FI1a & FI1b) -/

example (P Q T S : List RatQ) (alpha gamma : RatQ)
    (hPQ : P.length = Q.length) (hPT : P.length = T.length) (hPS : P.length = S.length)
    (hgamma : RatQ.le RatQ.zero gamma)
    (hT : ∀ t ∈ T, RatQ.le RatQ.zero t ∧ RatQ.le t RatQ.one)
    (hS : ∀ s ∈ S, RatQ.le RatQ.zero s)
    (hSlacks : ∀ i (hP : i < P.length) (hQ : i < Q.length) (hS : i < S.length),
      RatQ.le (RatQ.sub (RatQ.mul gamma (P[i])) (Q[i])) (S[i]))
    (hPower : RatQ.le alpha (sumRatQ (MetaVLF.zipMul P T))) :
    RatQ.le (MetaVLF.betaDualWithSlacks gamma alpha S) (sumRatQ (MetaVLF.zipMul Q T)) :=
  MetaVLF.meta_converse_lp_weak_duality_arbitrary_m P Q T S alpha gamma
    hPQ hPT hPS hgamma hT hS hSlacks hPower

/-- info: 'FiniteInfoCert.MetaVLF.meta_converse_lp_weak_duality_arbitrary_m' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.meta_converse_lp_weak_duality_arbitrary_m

example (M kM : Nat) (hM : M ≥ 2) (hlo : 2 ^ kM ≤ M) (hhi : M < 2 ^ (kM + 1)) :
    RatQ.le (RatQ.ofNat kM) (MetaVLF.huffmanLen M kM hM) ∧
    RatQ.lt (MetaVLF.huffmanLen M kM hM) (RatQ.ofNat (kM + 1)) :=
  MetaVLF.huffman_prefix_len_bounds M kM hM hlo hhi

/-- info: 'FiniteInfoCert.MetaVLF.huffman_prefix_len_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.huffman_prefix_len_bounds

example (M kM : Nat) (hM : M ≥ 2) (hlo : 2 ^ kM ≤ M) (eps delta : RatQ)
    (hdelta : RatQ.lt delta RatQ.one) :
    RatQ.le RatQ.zero (MetaVLF.becVlfOptimalTime M kM hM eps delta hdelta) :=
  MetaVLF.bec_vlf_optimal_time_nonneg M kM hM hlo eps delta hdelta

/-- info: 'FiniteInfoCert.MetaVLF.bec_vlf_optimal_time_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.bec_vlf_optimal_time_nonneg

example (C C1 : RatQ) (hC : RatQ.lt RatQ.zero C) (hC1 : RatQ.lt RatQ.zero C1) (hle : RatQ.le C C1) :
    let coeff := RatQ.neg (RatQ.divPos C C1 ((RatQ.pos_iff C1).mp hC1))
    RatQ.le (RatQ.ofInt (-1)) coeff ∧ RatQ.lt coeff RatQ.zero :=
  MetaVLF.vlf_second_order_coeff_beats_ppv C C1 hC hC1 hle

/-- info: 'FiniteInfoCert.MetaVLF.vlf_second_order_coeff_beats_ppv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.vlf_second_order_coeff_beats_ppv

example (T : List RatQ) (hTlen : T.length = 2)
    (hT : ∀ t ∈ T, RatQ.le RatQ.zero t ∧ RatQ.le t RatQ.one)
    (hPow : RatQ.le MetaVLF.bug1a_alpha (sumRatQ (MetaVLF.zipMul MetaVLF.bug1a_P T))) :
    ¬ RatQ.le (sumRatQ (MetaVLF.zipMul MetaVLF.bug1a_Q T)) ⟨1, 4, by decide⟩ :=
  MetaVLF.bug1a_no_feasible_test T hTlen hT hPow

/-- info: 'FiniteInfoCert.MetaVLF.bug1a_no_feasible_test' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.bug1a_no_feasible_test

example :
    RatQ.eqv (MetaVLF.huffmanLen 3 1 (by decide)) ⟨5, 3, by decide⟩ ∧
    RatQ.eqv (MetaVLF.becVlfUnclamped 3 1 (by decide) RatQ.zero ⟨1, 2, by decide⟩ (by decide)) ⟨10, 3, by decide⟩ ∧
    RatQ.eqv (MetaVLF.becVlfUnclamped 3 1 (by decide) ⟨3, 4, by decide⟩ ⟨1, 2, by decide⟩ (by decide)) ⟨-5, 12, by decide⟩ ∧
    RatQ.lt (MetaVLF.becVlfUnclamped 3 1 (by decide) ⟨3, 4, by decide⟩ ⟨1, 2, by decide⟩ (by decide)) RatQ.zero ∧
    RatQ.eqv (MetaVLF.becVlfOptimalTime 3 1 (by decide) ⟨3, 4, by decide⟩ ⟨1, 2, by decide⟩ (by decide)) RatQ.zero :=
  MetaVLF.bug1b_bec_vlf_refutation

/-- info: 'FiniteInfoCert.MetaVLF.bug1b_bec_vlf_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.bug1b_bec_vlf_refutation

/-! ### Pillar 2: ORBGRAND U-Statistic Decomposition & Expectation Barrier (FI2a & FI2b) -/

example (pairs : List (Int × Nat)) (hn : pairs.length ≥ 2) :
    RatQ.eqv (ORBGRAND.metricD pairs hn)
      (RatQ.add (ORBGRAND.diagTerm pairs hn)
        (RatQ.mul (ORBGRAND.uStatScale pairs.length hn) (ORBGRAND.uStat pairs hn))) :=
  ORBGRAND.orbgrand_u_stat_exact_decomp_arbitrary_n pairs hn

/-- info: 'FiniteInfoCert.ORBGRAND.orbgrand_u_stat_exact_decomp_arbitrary_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.orbgrand_u_stat_exact_decomp_arbitrary_n

example (pairs : List (Int × Nat)) (hn : pairs.length ≥ 2) (hbin : ∀ p ∈ pairs, p.2 ≤ 1) :
    RatQ.le RatQ.zero (ORBGRAND.diagTerm pairs hn) ∧
    RatQ.le (ORBGRAND.diagTerm pairs hn) ⟨1, pairs.length, nat_pos_of_ge_two hn⟩ :=
  ORBGRAND.orbgrand_diag_gap_le_inv_n pairs hn hbin

/-- info: 'FiniteInfoCert.ORBGRAND.orbgrand_diag_gap_le_inv_n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.orbgrand_diag_gap_le_inv_n

example (u p : List RatQ) (hlen : u.length = p.length) (hm : u.length > 0)
    (huPos : ∀ x ∈ u, RatQ.lt RatQ.zero x)
    (huMean : RatQ.eqv (sumRatQ u) ⟨(u.length : Int), 2, by decide⟩)
    (hpCalib : ∀ y ∈ p, RatQ.lt RatQ.zero y ∧ RatQ.lt y ⟨1, 2, by decide⟩) :
    RatQ.lt RatQ.zero (ORBGRAND.metricExpectation u p hm) ∧
    RatQ.lt (ORBGRAND.metricExpectation u p hm) ⟨1, 4, by decide⟩ :=
  ORBGRAND.orbgrand_mu_strict_lt_quarter_arbitrary_m u p hlen hm huPos huMean hpCalib

/-- info: 'FiniteInfoCert.ORBGRAND.orbgrand_mu_strict_lt_quarter_arbitrary_m' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.orbgrand_mu_strict_lt_quarter_arbitrary_m

example (u p : List Int) (hlen : u.length = p.length)
    (hu : NondecreasingInt u) (hp : NonincreasingInt p) :
    (u.length : Int) * dotInt u p ≤ sumInt u * sumInt p :=
  ORBGRAND.orbgrand_chebyshev_tightening u p hlen hu hp

/-- info: 'FiniteInfoCert.ORBGRAND.orbgrand_chebyshev_tightening' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.orbgrand_chebyshev_tightening

example :
    RatQ.eqv (ORBGRAND.uStat ORBGRAND.bug2a_pairs (by decide)) RatQ.zero ∧
    RatQ.eqv (ORBGRAND.metricD ORBGRAND.bug2a_pairs (by decide)) ⟨1, 16, by decide⟩ ∧
    ¬ RatQ.eqv (ORBGRAND.metricD ORBGRAND.bug2a_pairs (by decide))
        (RatQ.mul (ORBGRAND.uStatScale 4 (by decide)) (ORBGRAND.uStat ORBGRAND.bug2a_pairs (by decide))) :=
  ORBGRAND.bug2a_dropped_diagonal_refutation

/-- info: 'FiniteInfoCert.ORBGRAND.bug2a_dropped_diagonal_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.bug2a_dropped_diagonal_refutation

example :
    RatQ.eqv (sumRatQ ORBGRAND.bug2b_u) ⟨4, 2, by decide⟩ ∧
    RatQ.eqv (ORBGRAND.metricExpectation ORBGRAND.bug2b_u ORBGRAND.bug2b_p (by decide)) ⟨3, 10, by decide⟩ ∧
    RatQ.lt ⟨1, 4, by decide⟩ (ORBGRAND.metricExpectation ORBGRAND.bug2b_u ORBGRAND.bug2b_p (by decide)) :=
  ORBGRAND.bug2b_miscalibrated_llr_refutation

/-- info: 'FiniteInfoCert.ORBGRAND.bug2b_miscalibrated_llr_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.bug2b_miscalibrated_llr_refutation

/-! ### Pillar 3: q-Deformed Edgeworth Skewness Absorption & Nonnegative Cutoff (FI3a & FI3b) -/

example (n : Nat) (hn : n > 0) (alpha T V z : RatQ)
    (hV : RatQ.lt RatQ.zero V) (hz : ¬ RatQ.eqv (RatQ.sq z) RatQ.one) :
    RatQ.eqv (EdgeworthQ.qShiftWithN n hn alpha V z) (EdgeworthQ.cfSkewShift T V z hV) ↔
    RatQ.eqv (RatQ.mul (RatQ.ofNat 3) (RatQ.mul alpha (RatQ.sq V))) T :=
  EdgeworthQ.q_absorption_iff_three_alpha_v_sq_eq_t n hn alpha T V z hV hz

/-- info: 'FiniteInfoCert.EdgeworthQ.q_absorption_iff_three_alpha_v_sq_eq_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.q_absorption_iff_three_alpha_v_sq_eq_t

example (z c : RatQ) :
    RatQ.lt (EdgeworthQ.edgeworthE3 z c) RatQ.zero ↔
    RatQ.lt (RatQ.ofNat 6) (RatQ.mul c (RatQ.sub (RatQ.mul (RatQ.ofNat 3) z) (RatQ.pow z 3))) :=
  EdgeworthQ.edgeworth_cubic_negativity_criterion z c

/-- info: 'FiniteInfoCert.EdgeworthQ.edgeworth_cubic_negativity_criterion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.edgeworth_cubic_negativity_criterion

example :
    RatQ.eqv (EdgeworthQ.edgeworthE3 ⟨-5, 2, by decide⟩ ⟨77, 100, by decide⟩) ⟨-41, 960, by decide⟩ ∧
    RatQ.lt (EdgeworthQ.edgeworthE3 ⟨-5, 2, by decide⟩ ⟨77, 100, by decide⟩) RatQ.zero :=
  EdgeworthQ.bms_01_09_n12_edgeworth_strictly_negative

/-- info: 'FiniteInfoCert.EdgeworthQ.bms_01_09_n12_edgeworth_strictly_negative' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.bms_01_09_n12_edgeworth_strictly_negative

example :
    let V := RatQ.ofNat 2
    let T := RatQ.ofNat 12
    let z := RatQ.ofNat 3
    let alphaBad : RatQ := ⟨1, 2, by decide⟩
    RatQ.eqv (RatQ.sub (EdgeworthQ.qShift alphaBad V z) (EdgeworthQ.cfSkewShift T V z (by decide))) (RatQ.ofInt (-4)) ∧
    ¬ RatQ.eqv (EdgeworthQ.qShift alphaBad V z) (EdgeworthQ.cfSkewShift T V z (by decide)) :=
  EdgeworthQ.bug3a_wrong_alpha_factor2_refutation

/-- info: 'FiniteInfoCert.EdgeworthQ.bug3a_wrong_alpha_factor2_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.bug3a_wrong_alpha_factor2_refutation

example :
    ¬ (∀ z : RatQ, RatQ.le RatQ.zero (EdgeworthQ.edgeworthE3 z ⟨77, 100, by decide⟩)) :=
  EdgeworthQ.bug3b_classical_edgeworth_global_nonneg_refutation

/-- info: 'FiniteInfoCert.EdgeworthQ.bug3b_classical_edgeworth_global_nonneg_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.bug3b_classical_edgeworth_global_nonneg_refutation

/-! ### Pillar 4: VURC Multi-Shell Packing & Gaussian-MAC SIC SINR (FI4a & FI4b) -/

example (x y : List RatQ) (r1 r2 d : RatQ)
    (hlen : x.length = y.length) (hr2 : RatQ.le RatQ.zero r2) (hd : RatQ.lt RatQ.zero d)
    (hgap : RatQ.le (RatQ.add r2 d) r1)
    (hx : RatQ.eqv (normSqRatQ x) (RatQ.sq r1)) (hy : RatQ.eqv (normSqRatQ y) (RatQ.sq r2)) :
    RatQ.le (RatQ.sq d) (distSqRatQ x y) :=
  VURCMAC.vurc_concentric_shell_separation_arbitrary_n x y r1 r2 d hlen hr2 hd hgap hx hy

/-- info: 'FiniteInfoCert.VURCMAC.vurc_concentric_shell_separation_arbitrary_n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.vurc_concentric_shell_separation_arbitrary_n

example (lam : RatQ) (h0 : RatQ.le RatQ.zero lam) (h1 : RatQ.le lam RatQ.one)
    (u v : List RatQ) (hlen : u.length = v.length) :
    RatQ.le (normSqRatQ (VURCMAC.convexCombQ lam u v))
      (RatQ.add (RatQ.mul lam (normSqRatQ u)) (RatQ.mul (RatQ.sub RatQ.one lam) (normSqRatQ v))) :=
  VURCMAC.euclidean_norm_sq_convex_arbitrary_n lam h0 h1 u v hlen

/-- info: 'FiniteInfoCert.VURCMAC.euclidean_norm_sq_convex_arbitrary_n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.euclidean_norm_sq_convex_arbitrary_n

example (sig sigma2 interf : RatQ)
    (hsig : RatQ.lt RatQ.zero sig) (hs2 : RatQ.lt RatQ.zero sigma2) (hint : RatQ.lt RatQ.zero interf) :
    have hden : (RatQ.add sigma2 interf).num > 0 := by
      have h1 := (RatQ.pos_iff sigma2).mp hs2
      have h2 := (RatQ.pos_iff interf).mp hint
      unfold RatQ.add; dsimp only
      exact Int.add_pos (Int.mul_pos h1 (RatQ.den_pos_int interf)) (Int.mul_pos h2 (RatQ.den_pos_int sigma2))
    RatQ.lt RatQ.zero (VURCMAC.macSicSinr sig sigma2 interf hden) ∧
    RatQ.lt (VURCMAC.macSicSinr sig sigma2 interf hden)
      (VURCMAC.singleUserSnr sig sigma2 ((RatQ.pos_iff sigma2).mp hs2)) :=
  VURCMAC.mac_sic_sinr_strict_interference_penalty_arbitrary_K sig sigma2 interf hsig hs2 hint

/-- info: 'FiniteInfoCert.VURCMAC.mac_sic_sinr_strict_interference_penalty_arbitrary_K' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.mac_sic_sinr_strict_interference_penalty_arbitrary_K

example :
    RatQ.eqv (normSqRatQ VURCMAC.bug4a_x) (RatQ.sq (RatQ.ofNat 2)) ∧
    RatQ.eqv (normSqRatQ VURCMAC.bug4a_y) (RatQ.sq ⟨3, 2, by decide⟩) ∧
    RatQ.eqv (distSqRatQ VURCMAC.bug4a_x VURCMAC.bug4a_y) ⟨1, 4, by decide⟩ ∧
    RatQ.lt (distSqRatQ VURCMAC.bug4a_x VURCMAC.bug4a_y) (RatQ.sq RatQ.one) :=
  VURCMAC.bug4a_subdistance_shell_collision_refutation

/-- info: 'FiniteInfoCert.VURCMAC.bug4a_subdistance_shell_collision_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.bug4a_subdistance_shell_collision_refutation

example :
    RatQ.eqv (VURCMAC.macSicSinr RatQ.one RatQ.one RatQ.one (by decide)) ⟨1, 2, by decide⟩ ∧
    RatQ.eqv (VURCMAC.singleUserSnr RatQ.one RatQ.one (by decide)) RatQ.one ∧
    RatQ.lt (VURCMAC.macSicSinr RatQ.one RatQ.one RatQ.one (by decide))
      (VURCMAC.singleUserSnr RatQ.one RatQ.one (by decide)) :=
  VURCMAC.bug4b_dropped_interference_refutation

/-- info: 'FiniteInfoCert.VURCMAC.bug4b_dropped_interference_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.bug4b_dropped_interference_refutation

/-! ### Pillar 5 & Compositional Pipeline: Blocked/Tensor Reed-Muller (FI5a & FI5b) -/

example (c1 c2 mask : List Bool) (dMin : Nat)
    (h12 : c1.length = c2.length) (h1m : c1.length = mask.length)
    (hdist : TensorRM.hammingDist c1 c2 ≥ dMin) (herase : TensorRM.erasureCount mask < dMin) :
    TensorRM.unerasedDiffCount c1 c2 mask ≥ dMin - TensorRM.erasureCount mask ∧
    TensorRM.unerasedDiffCount c1 c2 mask ≥ 1 :=
  TensorRM.rm_unique_erasure_recovery_lt_dmin c1 c2 mask dMin h12 h1m hdist herase

/-- info: 'FiniteInfoCert.TensorRM.rm_unique_erasure_recovery_lt_dmin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.rm_unique_erasure_recovery_lt_dmin

example (r m h : Nat) (hle : h ≤ m) :
    RatQ.le RatQ.zero (RatQ.sub (TensorRM.rmRate r (m - h)) (TensorRM.rmRate r m)) :=
  TensorRM.blocked_rm_rate_gap_nonneg r m h hle

/-- info: 'FiniteInfoCert.TensorRM.blocked_rm_rate_gap_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.blocked_rm_rate_gap_nonneg

example (ds : List Nat) (hne : ds.length ≥ 1) (hpos : ∀ d ∈ ds, d ≥ 1) :
    2 * TensorRM.tensorMaxDist ds * TensorRM.tensorAdvRadius ds < TensorRM.tensorDist ds ∧
    TensorRM.tensorDist ds ≤ 2 * TensorRM.tensorMaxDist ds * (TensorRM.tensorAdvRadius ds + 1) :=
  TensorRM.tensor_adversarial_radius_characterization ds hne hpos

/-- info: 'FiniteInfoCert.TensorRM.tensor_adversarial_radius_characterization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.tensor_adversarial_radius_characterization

example (c1 : MetaVLF.MetaVLFCert) (c2 : ORBGRAND.ORBGRANDCert)
    (c3 : EdgeworthQ.EdgeworthQCert) (c4 : VURCMAC.VURCMACCert) (c5 : TensorRM.TensorRMCert)
    (hok : TensorRM.verifyFiniteInfoPipeline c1 c2 c3 c4 c5 = true) :
    (RatQ.le (RatQ.mul (RatQ.ofNat c1.M)
      (MetaVLF.betaDual c1.gamma (RatQ.sub RatQ.one c1.eps) c1.P c1.Q)) RatQ.one) ∧
    (∃ hn : c2.pairs.length ≥ 2,
      RatQ.eqv (ORBGRAND.metricD c2.pairs hn)
        (RatQ.add (ORBGRAND.diagTerm c2.pairs hn)
          (RatQ.mul (ORBGRAND.uStatScale c2.pairs.length hn) (ORBGRAND.uStat c2.pairs hn)))) ∧
    (RatQ.eqv (RatQ.mul (RatQ.ofNat 3) (RatQ.mul c3.alpha (RatQ.sq c3.V))) c3.T ∧
      RatQ.le RatQ.zero (EdgeworthQ.edgeworthE3 c3.z c3.c)) ∧
    (RatQ.le (RatQ.sq c4.d) (distSqRatQ c4.x c4.y) ∧
      sumNat (c4.outerCount :: c4.innerCounts) > c4.outerCount) ∧
    (RatQ.le RatQ.zero (RatQ.sub (TensorRM.rmRate c5.r (c5.m - c5.h)) (TensorRM.rmRate c5.r c5.m)) ∧
      2 * TensorRM.tensorMaxDist c5.tensorDists * c5.advErrorsClaim < TensorRM.tensorDist c5.tensorDists) :=
  TensorRM.verifyFiniteInfoPipeline_sound c1 c2 c3 c4 c5 hok

/-- info: 'FiniteInfoCert.TensorRM.verifyFiniteInfoPipeline_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.verifyFiniteInfoPipeline_sound

example :
    TensorRM.rmDist 1 3 = 4 ∧
    TensorRM.hammingDist TensorRM.bug5a_c0 TensorRM.bug5a_c1 = 4 ∧
    TensorRM.erasureCount TensorRM.bug5a_mask = 4 ∧
    TensorRM.unerasedDiffCount TensorRM.bug5a_c0 TensorRM.bug5a_c1 TensorRM.bug5a_mask = 0 :=
  TensorRM.bug5a_rm13_four_erasures_refutation

/-- info: 'FiniteInfoCert.TensorRM.bug5a_rm13_four_erasures_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.bug5a_rm13_four_erasures_refutation

example :
    TensorRM.tensorDist [4, 4, 4] = 64 ∧
    2 * 8 < TensorRM.tensorDist [4, 4, 4] ∧
    TensorRM.tensorAdvRadius [4, 4, 4] = 7 ∧
    ¬ (2 * TensorRM.tensorMaxDist [4, 4, 4] * 8 < TensorRM.tensorDist [4, 4, 4]) :=
  TensorRM.bug5b_tensor_444_eight_errors_refutation

/-- info: 'FiniteInfoCert.TensorRM.bug5b_tensor_444_eight_errors_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.bug5b_tensor_444_eight_errors_refutation
