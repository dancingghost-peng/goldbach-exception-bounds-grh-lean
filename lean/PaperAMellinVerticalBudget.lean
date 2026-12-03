import PaperAMellinSamplingBudget

/-! The numerical budget for the left vertical line. -/

noncomputable section
open MeasureTheory
open scoped FourierTransform
set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem mellin_vertical_integral_le32 {q : ℕ} [NeZero q]
    {f h : ℝ → ℂ} {D : ℝ} (hD : 0 < D)
    (hf : Integrable f) (hfTwo : MemLp f 2) (hh : Integrable h) (hhTwo : MemLp h 2)
    (hDeriv : ∀ ξ : ℝ, 𝓕 h ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * 𝓕 f ξ)
    (hfBound : (∫ v : ℝ, ‖f v‖ ^ 2) ≤ 4)
    (hhBound : (∫ v : ℝ, ‖h v‖ ^ 2) ≤ 196 * D ^ 2) :
    (5 / (2 * Real.pi) : ℝ) *
      (∫ t : ℝ, PaperADirichletFoundation.paperUq q t * ‖mellinFourierTrace f t‖) ≤
        32 * Real.sqrt D * mellinLogBudget q (7 * D) := by
  have hCS := mellinFourierTrace_cauchy_of_budgets (q := q) hD hf hfTwo hh hhTwo
    hDeriv hfBound hhBound
  norm_num only [show (4 + (196 : ℝ) / 49) = 8 by norm_num] at hCS
  calc
    _ ≤ (5 / (2 * Real.pi) : ℝ) *
        ((21 / 10 : ℝ) * mellinLogBudget q (7 * D) * Real.sqrt (14 * Real.pi) *
          Real.sqrt D * Real.sqrt 8) :=
      mul_le_mul_of_nonneg_left hCS.2 (by positivity)
    _ = ((5 / (2 * Real.pi) : ℝ) * (21 / 10) * Real.sqrt (14 * Real.pi) * Real.sqrt 8) *
        (Real.sqrt D * mellinLogBudget q (7 * D)) := by ring
    _ ≤ _ := by
      have hLog : 0 ≤ mellinLogBudget q (7 * D) := by
        linarith [mellinLogBudget_ge_ten (q := q) (show 0 < 7 * D by positivity)]
      have hc := mul_le_mul_of_nonneg_right mellin_vertical_coefficient_lt.le
        (show 0 ≤ Real.sqrt D * mellinLogBudget q (7 * D) by positivity)
      simpa only [mul_assoc] using hc

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.mellin_vertical_integral_le32
#print axioms GoldbachAudit.PaperA.mellin_vertical_integral_le32
