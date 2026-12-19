import FiniteInfoCert

-- Negative control 09 (BUG5a / FI5a): falsely claiming RM(1,3) uniquely recovers e = 4 erasures on hyperplane x_1 = 0.
open FiniteInfoCert

theorem neg_09_rm13_four_erasures_false :
    TensorRM.unerasedDiffCount TensorRM.bug5a_c0 TensorRM.bug5a_c1 TensorRM.bug5a_mask ≥ 1 := by
  decide
