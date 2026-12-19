import FiniteInfoCert

-- Negative control 10 (BUG5b / FI5b): falsely claiming e = 8 adversarial errors satisfy Thm. 5 on tensor code d=(4,4,4).
open FiniteInfoCert

theorem neg_10_tensor_444_eight_errors_false :
    2 * TensorRM.tensorMaxDist [4, 4, 4] * 8 < TensorRM.tensorDist [4, 4, 4] := by
  decide
