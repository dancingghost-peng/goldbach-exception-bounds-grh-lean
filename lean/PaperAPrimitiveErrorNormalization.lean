import PaperATwistedMellinBounds

noncomputable section
set_option autoImplicit false
namespace GoldbachAudit.PaperA

theorem primitive_error_normalization {X : ℝ} (hX : 0 < X) (D b : ℝ) :
    44 * Real.sqrt (X * D) * b + 32 * X ^ (1 / 4 : ℝ) * Real.sqrt D * b =
      (44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * D) * b := by
  have hScale : X ^ (-1 / 4 : ℝ) * Real.sqrt X = X ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX]
    norm_num
  rw [Real.sqrt_mul hX.le]
  linear_combination -32 * Real.sqrt D * b * hScale

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.primitive_error_normalization
#print axioms GoldbachAudit.PaperA.primitive_error_normalization
