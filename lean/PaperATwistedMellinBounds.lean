import PaperAMellinPhysicalBudgets
import PaperAMellinSamplingBudget
import PaperAMellinVerticalBudget
import PaperATwistedMellinActualRegularity
import PaperADirichletFiniteContour
import PaperAZetaZeroEnumeration

/-! Actual Mellin sampling and vertical budgets. No physical norm or
weighted-integrability estimates occur as hypotheses in these endpoints. -/

noncomputable section
open MeasureTheory Complex Complex.Hadamard
open scoped FourierTransform
open PaperADirichletFoundation
set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperTwistedMellin_actual_weighted_sampling_integral {q : ℕ} [NeZero q]
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    Integrable (fun t : ℝ => paperUq q t *
      (‖paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)‖ +
        ‖deriv (fun t : ℝ => paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)) t‖)) ∧
      (13 / 24 : ℝ) * (∫ t : ℝ, paperUq q t *
        (‖paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)‖ +
          ‖deriv (fun t : ℝ => paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)) t‖)) ≤
        44 * Real.sqrt (1 + |B|) * mellinLogBudget q (7 * (1 + |B|)) := by
  have h := mellin_pair_sampling_integral_le (q := q) (show 0 < 1 + |B| by positivity)
    (paperTwistedMellinPhysical_integrable hs0 hs1 B)
    (paperTwistedMellinPhysical_memLp_two hs0 hs1 B)
    (paperTwistedMellinPhysicalDerivative_integrable hs0 hs1 B)
    (paperTwistedMellinPhysicalDerivative_memLp_two hs0 hs1 B)
    (paperTwistedMellinPhysical_moment_integrable hs0 hs1 B)
    (paperTwistedMellinPhysical_moment_memLp_two hs0 hs1 B)
    (paperTwistedMellinPhysicalMomentDerivative_integrable hs0 hs1 B)
    (paperTwistedMellinPhysicalMomentDerivative_memLp_two hs0 hs1 B)
    (paperTwistedPhysical_fourier_derivative_frequency (by linarith) B)
    (paperTwistedPhysical_actual_moment_fourier_derivative hs0 hs1 B)
    (paperTwistedMellinPhysical_square_integral_le_four hs0 hs1 B)
    (paperTwistedMellinPhysicalDerivative_square_integral_le hs0 hs1 B)
    (paperTwistedMellinPhysical_moment_square_integral_le_four hs0 hs1 B)
    (paperTwistedMellinPhysicalMomentDerivative_square_integral_le hs0 hs1 B)
  rw [paperTwistedMellin_actual_vertical_deriv_eq hs0 hs1 B]
  simpa only [paperTwistedMellin_eq_fourier, paperTwistedMellinVerticalDerivative,
    norm_mul, norm_neg, norm_I, one_mul, mellinFourierTrace] using h

theorem paperTwistedMellin_actual_vertical_budget {q : ℕ} [NeZero q]
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    Integrable (fun t : ℝ => paperUq q t *
      ‖paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)‖) ∧
      (5 / (2 * Real.pi) : ℝ) * (∫ t : ℝ, paperUq q t *
        ‖paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)‖) ≤
        32 * Real.sqrt (1 + |B|) * mellinLogBudget q (7 * (1 + |B|)) := by
  have hD : 0 < 1 + |B| := by positivity
  have hg := paperTwistedMellinPhysical_integrable hs0 hs1 B
  have hgTwo := paperTwistedMellinPhysical_memLp_two hs0 hs1 B
  have hh := paperTwistedMellinPhysicalDerivative_integrable hs0 hs1 B
  have hhTwo := paperTwistedMellinPhysicalDerivative_memLp_two hs0 hs1 B
  have hDeriv := paperTwistedPhysical_fourier_derivative_frequency (by linarith : 0 < sigma) B
  have hgBound := paperTwistedMellinPhysical_square_integral_le_four hs0 hs1 B
  have hhBound := paperTwistedMellinPhysicalDerivative_square_integral_le hs0 hs1 B
  have hi := (mellinFourierTrace_cauchy_of_budgets (q := q) hD hg hgTwo hh hhTwo
    hDeriv hgBound hhBound).1
  have hb := mellin_vertical_integral_le32 (q := q) hD hg hgTwo hh hhTwo hDeriv hgBound hhBound
  constructor
  · simpa only [paperTwistedMellin_eq_fourier, mellinFourierTrace] using hi
  · simpa only [paperTwistedMellin_eq_fourier, mellinFourierTrace] using hb

theorem paperTwistedMellin_nonprincipal_zero_sum_le44 {q : ℕ} [NeZero q]
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    Summable (fun p : PaperZeroIndex χ => ‖paperTwistedMellin B (dirichletZeroPoint χ p)‖) ∧
      (∑' p : PaperZeroIndex χ, ‖paperTwistedMellin B (dirichletZeroPoint χ p)‖) ≤
        44 * Real.sqrt (1 + |B|) * mellinLogBudget q (7 * (1 + |B|)) := by
  have hw := paperTwistedMellin_actual_weighted_sampling_integral (q := q)
    (sigma := 1 / 2) (by norm_num) (by norm_num) B
  have hs := PaperAFTCSampling.paperZeroSampling_le grh hχ hPrimitive
    (paperTwistedMellin_actual_vertical_contDiff (sigma := 1 / 2) (by norm_num) (by norm_num) B) hw.1
  have hPoint (p : PaperZeroIndex χ) : dirichletZeroPoint χ p =
      ((1 / 2 : ℝ) : ℂ) + ((divisorZeroIndex₀_val p).im : ℂ) * I := by
    apply Complex.ext
    · have h := paperCompletedL_zero_re_eq_half grh hχ hPrimitive (paperCompletedL_index_eq_zero hχ p)
      simpa only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
        mul_zero, sub_zero, zero_mul, add_zero] using h
    · simp [dirichletZeroPoint]
  simp_rw [hPoint]
  exact ⟨hs.1, hs.2.trans hw.2⟩

theorem paperTwistedMellin_zeta_zero_sum_le44 (grh : PrimitiveDirichletGRH) (B : ℝ) :
    Summable (fun p : PaperAZetaFoundation.PaperZetaZeroIndex =>
      ‖paperTwistedMellin B (divisorZeroIndex₀_val p + 2)‖) ∧
      (∑' p : PaperAZetaFoundation.PaperZetaZeroIndex,
        ‖paperTwistedMellin B (divisorZeroIndex₀_val p + 2)‖) ≤
        44 * Real.sqrt (1 + |B|) * mellinLogBudget 1 (7 * (1 + |B|)) := by
  have hw := paperTwistedMellin_actual_weighted_sampling_integral (q := 1)
    (sigma := 1 / 2) (by norm_num) (by norm_num) B
  have hs := PaperAZetaFoundation.paperZetaZeroSampling_le grh
    (paperTwistedMellin_actual_vertical_contDiff (sigma := 1 / 2) (by norm_num) (by norm_num) B) hw.1
  have hPoint (p : PaperAZetaFoundation.PaperZetaZeroIndex) : divisorZeroIndex₀_val p + 2 =
      ((1 / 2 : ℝ) : ℂ) + ((divisorZeroIndex₀_val p).im : ℂ) * I := by
    apply Complex.ext
    · have h := PaperAZetaFoundation.paperZetaCompletion_zero_re_eq_half grh
        (PaperAZetaFoundation.paperZetaCompletion_index_eq_zero p)
      simpa only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
        mul_zero, sub_zero, zero_mul, add_zero] using h
    · simp
  simp_rw [hPoint]
  exact ⟨hs.1, hs.2.trans hw.2⟩

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperTwistedMellin_actual_weighted_sampling_integral
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_actual_weighted_sampling_integral
#check GoldbachAudit.PaperA.paperTwistedMellin_actual_vertical_budget
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_actual_vertical_budget
#check GoldbachAudit.PaperA.paperTwistedMellin_nonprincipal_zero_sum_le44
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_nonprincipal_zero_sum_le44
#check GoldbachAudit.PaperA.paperTwistedMellin_zeta_zero_sum_le44
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_zeta_zero_sum_le44
