import FiniteInfoCert

/-
  FiniteInfoCert — Comprehensive Constructive Axiom Audit (Lean 4.37.0)
  Enforces ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `native_decide`,
  ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO `bv_decide`,
  ZERO `grind` across all headline theorems (strictly <= {propext, Quot.sound}).
-/

/-! ### RatQ Foundation (5 core theorems) -/

/-- info: 'FiniteInfoCert.cauchy_schwarz_ratQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.cauchy_schwarz_ratQ

/-- info: 'FiniteInfoCert.chebyshev_sum_opp_mono_int' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.chebyshev_sum_opp_mono_int

/-- info: 'FiniteInfoCert.binomSum_pascal_recurrence' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.binomSum_pascal_recurrence

/-- info: 'FiniteInfoCert.binomSum_full_eq_pow_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.binomSum_full_eq_pow_two

/-- info: 'FiniteInfoCert.binomSum_le_pow_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.binomSum_le_pow_two

/-! ### Pillar 1: MetaVLF (13 headline theorems) -/

/-- info: 'FiniteInfoCert.MetaVLF.meta_converse_lp_weak_duality_arbitrary_m' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.meta_converse_lp_weak_duality_arbitrary_m

/-- info: 'FiniteInfoCert.MetaVLF.meta_converse_canonical_dual_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.meta_converse_canonical_dual_sound

/-- info: 'FiniteInfoCert.MetaVLF.meta_converse_codebook_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.meta_converse_codebook_bound

/-- info: 'FiniteInfoCert.MetaVLF.huffman_prefix_len_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.huffman_prefix_len_bounds

/-- info: 'FiniteInfoCert.MetaVLF.huffman_strict_overhead_non_pow2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.huffman_strict_overhead_non_pow2

/-- info: 'FiniteInfoCert.MetaVLF.bec_vlf_optimal_time_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.bec_vlf_optimal_time_nonneg

/-- info: 'FiniteInfoCert.MetaVLF.bec_vlf_monotone_in_eps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.bec_vlf_monotone_in_eps

/-- info: 'FiniteInfoCert.MetaVLF.vlf_second_order_coeff_beats_ppv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.vlf_second_order_coeff_beats_ppv

/-- info: 'FiniteInfoCert.MetaVLF.vlf_second_order_coeff_strictly_beats_ppv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.vlf_second_order_coeff_strictly_beats_ppv

/-- info: 'FiniteInfoCert.MetaVLF.verifyMetaVLF_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.verifyMetaVLF_sound

/-- info: 'FiniteInfoCert.MetaVLF.bug1a_meta_converse_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.bug1a_meta_converse_refutation

/-- info: 'FiniteInfoCert.MetaVLF.bug1a_no_feasible_test' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.bug1a_no_feasible_test

/-- info: 'FiniteInfoCert.MetaVLF.bug1b_bec_vlf_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.MetaVLF.bug1b_bec_vlf_refutation

/-! ### Pillar 2: ORBGRAND (11 headline theorems) -/

/-- info: 'FiniteInfoCert.ORBGRAND.weightedRankSum_exact_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.weightedRankSum_exact_nat

/-- info: 'FiniteInfoCert.ORBGRAND.orbgrand_u_stat_exact_decomp_arbitrary_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.orbgrand_u_stat_exact_decomp_arbitrary_n

/-- info: 'FiniteInfoCert.ORBGRAND.orbgrand_metric_bounds_arbitrary_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.orbgrand_metric_bounds_arbitrary_n

/-- info: 'FiniteInfoCert.ORBGRAND.orbgrand_diag_gap_le_inv_n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.orbgrand_diag_gap_le_inv_n

/-- info: 'FiniteInfoCert.ORBGRAND.orb_rcu_monotone_in_M' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.orb_rcu_monotone_in_M

/-- info: 'FiniteInfoCert.ORBGRAND.orb_rcu_monotone_in_pcomp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.orb_rcu_monotone_in_pcomp

/-- info: 'FiniteInfoCert.ORBGRAND.orbgrand_mu_strict_lt_quarter_arbitrary_m' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.orbgrand_mu_strict_lt_quarter_arbitrary_m

/-- info: 'FiniteInfoCert.ORBGRAND.orbgrand_chebyshev_tightening' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.orbgrand_chebyshev_tightening

/-- info: 'FiniteInfoCert.ORBGRAND.verifyORBGRAND_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.verifyORBGRAND_sound

/-- info: 'FiniteInfoCert.ORBGRAND.bug2a_dropped_diagonal_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.bug2a_dropped_diagonal_refutation

/-- info: 'FiniteInfoCert.ORBGRAND.bug2b_miscalibrated_llr_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.ORBGRAND.bug2b_miscalibrated_llr_refutation

/-! ### Pillar 3: EdgeworthQ (10 headline theorems) -/

/-- info: 'FiniteInfoCert.EdgeworthQ.qShiftWithN_eqv_qShift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.qShiftWithN_eqv_qShift

/-- info: 'FiniteInfoCert.EdgeworthQ.q_absorption_iff_three_alpha_v_sq_eq_t' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.q_absorption_iff_three_alpha_v_sq_eq_t

/-- info: 'FiniteInfoCert.EdgeworthQ.q_absorption_optimal_alpha_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.q_absorption_optimal_alpha_exact

/-- info: 'FiniteInfoCert.EdgeworthQ.q_universal_order_matching_exponent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.q_universal_order_matching_exponent

/-- info: 'FiniteInfoCert.EdgeworthQ.edgeworth_cubic_negativity_criterion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.edgeworth_cubic_negativity_criterion

/-- info: 'FiniteInfoCert.EdgeworthQ.bms_01_09_n12_edgeworth_strictly_negative' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.bms_01_09_n12_edgeworth_strictly_negative

/-- info: 'FiniteInfoCert.EdgeworthQ.q_deformed_weight_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.q_deformed_weight_nonneg

/-- info: 'FiniteInfoCert.EdgeworthQ.verifyEdgeworthQ_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.verifyEdgeworthQ_sound

/-- info: 'FiniteInfoCert.EdgeworthQ.bug3a_wrong_alpha_factor2_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.bug3a_wrong_alpha_factor2_refutation

/-- info: 'FiniteInfoCert.EdgeworthQ.bug3b_classical_edgeworth_global_nonneg_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.EdgeworthQ.bug3b_classical_edgeworth_global_nonneg_refutation

/-! ### Pillar 4: VURCMAC (12 headline theorems) -/

/-- info: 'FiniteInfoCert.VURCMAC.distSq_expand_arbitrary_n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.distSq_expand_arbitrary_n

/-- info: 'FiniteInfoCert.VURCMAC.vurc_concentric_shell_separation_arbitrary_n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.vurc_concentric_shell_separation_arbitrary_n

/-- info: 'FiniteInfoCert.VURCMAC.vurc_multishell_strict_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.vurc_multishell_strict_dominance

/-- info: 'FiniteInfoCert.VURCMAC.scalar_sq_convex_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.scalar_sq_convex_identity

/-- info: 'FiniteInfoCert.VURCMAC.euclidean_norm_sq_convex_arbitrary_n' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.euclidean_norm_sq_convex_arbitrary_n

/-- info: 'FiniteInfoCert.VURCMAC.radial_nondecreasing_convex_comp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.radial_nondecreasing_convex_comp

/-- info: 'FiniteInfoCert.VURCMAC.mac_sic_sinr_strict_interference_penalty_arbitrary_K' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.mac_sic_sinr_strict_interference_penalty_arbitrary_K

/-- info: 'FiniteInfoCert.VURCMAC.sic_telescoping_union_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.sic_telescoping_union_bound

/-- info: 'FiniteInfoCert.VURCMAC.sic_telescoping_induction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.sic_telescoping_induction

/-- info: 'FiniteInfoCert.VURCMAC.verifyVURCMAC_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.verifyVURCMAC_sound

/-- info: 'FiniteInfoCert.VURCMAC.bug4a_subdistance_shell_collision_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.bug4a_subdistance_shell_collision_refutation

/-- info: 'FiniteInfoCert.VURCMAC.bug4b_dropped_interference_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.VURCMAC.bug4b_dropped_interference_refutation

/-! ### Pillar 5 & Compositional Pipeline: TensorRM (15 headline theorems) -/

/-- info: 'FiniteInfoCert.TensorRM.rm_plotkin_dim_and_dist_recurrence' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.rm_plotkin_dim_and_dist_recurrence

/-- info: 'FiniteInfoCert.TensorRM.rm_dim_le_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.rm_dim_le_len

/-- info: 'FiniteInfoCert.TensorRM.rm_unique_erasure_recovery_lt_dmin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.rm_unique_erasure_recovery_lt_dmin

/-- info: 'FiniteInfoCert.TensorRM.blocked_rm_subcode_of_interleaved_rm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.blocked_rm_subcode_of_interleaved_rm

/-- info: 'FiniteInfoCert.TensorRM.blocked_rm_dim_scaling' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.blocked_rm_dim_scaling

/-- info: 'FiniteInfoCert.TensorRM.blocked_rm_rate_gap_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.blocked_rm_rate_gap_nonneg

/-- info: 'FiniteInfoCert.TensorRM.tensor_code_dist_product_arbitrary_t' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.tensor_code_dist_product_arbitrary_t

/-- info: 'FiniteInfoCert.TensorRM.tensor_max_dist_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.tensor_max_dist_pos

/-- info: 'FiniteInfoCert.TensorRM.tensor_adversarial_radius_characterization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.tensor_adversarial_radius_characterization

/-- info: 'FiniteInfoCert.TensorRM.tensor_radius_le_unique_decoding' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.tensor_radius_le_unique_decoding

/-- info: 'FiniteInfoCert.TensorRM.tensor_adversarial_criterion_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.tensor_adversarial_criterion_iff

/-- info: 'FiniteInfoCert.TensorRM.verifyTensorRM_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.verifyTensorRM_sound

/-- info: 'FiniteInfoCert.TensorRM.verifyFiniteInfoPipeline_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.verifyFiniteInfoPipeline_sound

/-- info: 'FiniteInfoCert.TensorRM.bug5a_rm13_four_erasures_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.bug5a_rm13_four_erasures_refutation

/-- info: 'FiniteInfoCert.TensorRM.bug5b_tensor_444_eight_errors_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.TensorRM.bug5b_tensor_444_eight_errors_refutation

/-! ### Golden Vectors (7 kernel-checked theorems, 0 axioms) -/

/-- info: 'FiniteInfoCert.GoldenVectors.golden_vectors_count_eq_44' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.GoldenVectors.golden_vectors_count_eq_44

/-- info: 'FiniteInfoCert.GoldenVectors.all_meta_vlf_vectors_match' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.GoldenVectors.all_meta_vlf_vectors_match

/-- info: 'FiniteInfoCert.GoldenVectors.all_orbgrand_vectors_match' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.GoldenVectors.all_orbgrand_vectors_match

/-- info: 'FiniteInfoCert.GoldenVectors.all_edgeworth_q_vectors_match' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.GoldenVectors.all_edgeworth_q_vectors_match

/-- info: 'FiniteInfoCert.GoldenVectors.all_vurc_mac_vectors_match' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.GoldenVectors.all_vurc_mac_vectors_match

/-- info: 'FiniteInfoCert.GoldenVectors.all_tensor_rm_vectors_match' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.GoldenVectors.all_tensor_rm_vectors_match

/-- info: 'FiniteInfoCert.GoldenVectors.all_pipeline_vectors_match' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteInfoCert.GoldenVectors.all_pipeline_vectors_match
