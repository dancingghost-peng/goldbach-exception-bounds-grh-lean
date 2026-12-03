import PaperAMellinCauchyWeight

/-! Rationally checked roundings for the Mellin sampling and vertical constants. -/

noncomputable section
set_option autoImplicit false
namespace GoldbachAudit.PaperA

theorem mellin_sampling_coefficient_lt :
    (13 / 24 : ℝ) * (21 / 10) * Real.sqrt (14 * Real.pi) *
      (Real.sqrt 8 + Real.sqrt (4 + 225 / 49)) < 44 := by
  have hPi : Real.sqrt (14 * Real.pi) < (664 / 100 : ℝ) :=
    (Real.sqrt_lt (by positivity) (by norm_num)).2 (by nlinarith [Real.pi_lt_d4])
  have hEight : Real.sqrt 8 < (283 / 100 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hOther : Real.sqrt (4 + 225 / 49) < (294 / 100 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  calc
    _ ≤ (13 / 24 : ℝ) * (21 / 10) * (664 / 100) *
        (Real.sqrt 8 + Real.sqrt (4 + 225 / 49)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPi.le (by norm_num)) (by positivity)
    _ < (13 / 24 : ℝ) * (21 / 10) * (664 / 100) * ((283 / 100) + (294 / 100)) := by
      apply mul_lt_mul_of_pos_left (add_lt_add hEight hOther)
      norm_num
    _ < 44 := by norm_num

theorem mellin_vertical_coefficient_lt :
    (5 / (2 * Real.pi) : ℝ) * (21 / 10) * Real.sqrt (14 * Real.pi) * Real.sqrt 8 < 32 := by
  have hPi : Real.sqrt (14 * Real.pi) < (664 / 100 : ℝ) :=
    (Real.sqrt_lt (by positivity) (by norm_num)).2 (by nlinarith [Real.pi_lt_d4])
  have hEight : Real.sqrt 8 < (283 / 100 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hDen : 0 < (2 * Real.pi : ℝ) := by positivity
  apply (mul_lt_mul_iff_left₀ hDen).mp
  calc
    ((5 / (2 * Real.pi) : ℝ) * (21 / 10) * Real.sqrt (14 * Real.pi) * Real.sqrt 8) *
        (2 * Real.pi) = 5 * (21 / 10) * Real.sqrt (14 * Real.pi) * Real.sqrt 8 := by field_simp
    _ ≤ 5 * (21 / 10) * (664 / 100) * Real.sqrt 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPi.le (by norm_num)) (by positivity)
    _ < 5 * (21 / 10) * (664 / 100) * (283 / 100) := by nlinarith
    _ < 32 * (2 * Real.pi) := by linarith [Real.pi_gt_d2]

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.mellin_sampling_coefficient_lt
#print axioms GoldbachAudit.PaperA.mellin_sampling_coefficient_lt
#check GoldbachAudit.PaperA.mellin_vertical_coefficient_lt
#print axioms GoldbachAudit.PaperA.mellin_vertical_coefficient_lt
