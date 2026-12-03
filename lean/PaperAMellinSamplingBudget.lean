import PaperAMellinCauchySchwarz
import PaperAMellinConstants

/-! Sampling budgets at T=7D, before instantiating the actual physical functions. -/

noncomputable section
open MeasureTheory
open scoped FourierTransform
set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem mellinFourierTrace_cauchy_of_budgets {q : ℕ} [NeZero q]
    {f h : ℝ → ℂ} {D M : ℝ} (hD : 0 < D)
    (hf : Integrable f) (hfTwo : MemLp f 2) (hh : Integrable h) (hhTwo : MemLp h 2)
    (hDeriv : ∀ ξ : ℝ, 𝓕 h ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * 𝓕 f ξ)
    (hfBound : (∫ v : ℝ, ‖f v‖ ^ 2) ≤ 4)
    (hhBound : (∫ v : ℝ, ‖h v‖ ^ 2) ≤ M * D ^ 2) :
    Integrable (fun t : ℝ => PaperADirichletFoundation.paperUq q t * ‖mellinFourierTrace f t‖) ∧
      (∫ t : ℝ, PaperADirichletFoundation.paperUq q t * ‖mellinFourierTrace f t‖) ≤
        (21 / 10 : ℝ) * mellinLogBudget q (7 * D) * Real.sqrt (14 * Real.pi) *
          Real.sqrt D * Real.sqrt (4 + M / 49) := by
  have hCS := mellinFourierTrace_cauchy (q := q) (show 0 < 7 * D by positivity)
    hf hfTwo hh hhTwo hDeriv
  refine ⟨hCS.1, hCS.2.trans ?_⟩
  have hEnergy : (∫ v : ℝ, ‖f v‖ ^ 2) + (7 * D)⁻¹ ^ 2 * (∫ v : ℝ, ‖h v‖ ^ 2) ≤
      4 + M / 49 := by
    calc
      _ ≤ 4 + (7 * D)⁻¹ ^ 2 * (M * D ^ 2) :=
        add_le_add hfBound (mul_le_mul_of_nonneg_left hhBound (sq_nonneg _))
      _ = _ := by field_simp [hD.ne']; ring
  have hLog : 0 ≤ mellinLogBudget q (7 * D) := by
    linarith [mellinLogBudget_ge_ten (q := q) (show 0 < 7 * D by positivity)]
  calc
    _ ≤ (21 / 10 : ℝ) * mellinLogBudget q (7 * D) * Real.sqrt (2 * Real.pi * (7 * D)) *
        Real.sqrt (4 + M / 49) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEnergy) (by positivity)
    _ = _ := by
      rw [show 2 * Real.pi * (7 * D) = (14 * Real.pi) * D by ring,
        Real.sqrt_mul (by positivity : 0 ≤ 14 * Real.pi)]
      ring

theorem mellin_pair_sampling_integral_le {q : ℕ} [NeZero q]
    {f h f₁ h₁ : ℝ → ℂ} {D : ℝ} (hD : 0 < D)
    (hf : Integrable f) (hfTwo : MemLp f 2) (hh : Integrable h) (hhTwo : MemLp h 2)
    (hf₁ : Integrable f₁) (hf₁Two : MemLp f₁ 2) (hh₁ : Integrable h₁) (hh₁Two : MemLp h₁ 2)
    (hDeriv : ∀ ξ : ℝ, 𝓕 h ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * 𝓕 f ξ)
    (hDeriv₁ : ∀ ξ : ℝ, 𝓕 h₁ ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * 𝓕 f₁ ξ)
    (hfBound : (∫ v : ℝ, ‖f v‖ ^ 2) ≤ 4)
    (hhBound : (∫ v : ℝ, ‖h v‖ ^ 2) ≤ 196 * D ^ 2)
    (hf₁Bound : (∫ v : ℝ, ‖f₁ v‖ ^ 2) ≤ 4)
    (hh₁Bound : (∫ v : ℝ, ‖h₁ v‖ ^ 2) ≤ 225 * D ^ 2) :
    Integrable (fun t : ℝ => PaperADirichletFoundation.paperUq q t *
      (‖mellinFourierTrace f t‖ + ‖mellinFourierTrace f₁ t‖)) ∧
      (13 / 24 : ℝ) * (∫ t : ℝ, PaperADirichletFoundation.paperUq q t *
        (‖mellinFourierTrace f t‖ + ‖mellinFourierTrace f₁ t‖)) ≤
          44 * Real.sqrt D * mellinLogBudget q (7 * D) := by
  have h := mellinFourierTrace_cauchy_of_budgets (q := q) hD hf hfTwo hh hhTwo
    hDeriv hfBound hhBound
  have h₁ := mellinFourierTrace_cauchy_of_budgets (q := q) hD hf₁ hf₁Two hh₁ hh₁Two
    hDeriv₁ hf₁Bound hh₁Bound
  norm_num only [show (4 + (196 : ℝ) / 49) = 8 by norm_num] at h
  have hi : Integrable (fun t : ℝ => PaperADirichletFoundation.paperUq q t *
      (‖mellinFourierTrace f t‖ + ‖mellinFourierTrace f₁ t‖)) := by
    have hi' : Integrable (fun t : ℝ =>
        PaperADirichletFoundation.paperUq q t * ‖mellinFourierTrace f t‖ +
        PaperADirichletFoundation.paperUq q t * ‖mellinFourierTrace f₁ t‖) := h.1.add h₁.1
    simpa only [mul_add] using hi'
  refine ⟨hi, ?_⟩
  have hIntegral : (∫ t : ℝ, PaperADirichletFoundation.paperUq q t *
      (‖mellinFourierTrace f t‖ + ‖mellinFourierTrace f₁ t‖)) =
        (∫ t : ℝ, PaperADirichletFoundation.paperUq q t * ‖mellinFourierTrace f t‖) +
        (∫ t : ℝ, PaperADirichletFoundation.paperUq q t * ‖mellinFourierTrace f₁ t‖) := by
    simp_rw [mul_add]
    exact integral_add h.1 h₁.1
  rw [hIntegral]
  calc
    _ ≤ (13 / 24 : ℝ) *
        ((21 / 10 : ℝ) * mellinLogBudget q (7 * D) * Real.sqrt (14 * Real.pi) *
          Real.sqrt D * Real.sqrt 8 +
         (21 / 10 : ℝ) * mellinLogBudget q (7 * D) * Real.sqrt (14 * Real.pi) *
          Real.sqrt D * Real.sqrt (4 + 225 / 49)) :=
      mul_le_mul_of_nonneg_left (add_le_add h.2 h₁.2) (by norm_num)
    _ = ((13 / 24 : ℝ) * (21 / 10) * Real.sqrt (14 * Real.pi) *
        (Real.sqrt 8 + Real.sqrt (4 + 225 / 49))) *
        (Real.sqrt D * mellinLogBudget q (7 * D)) := by ring
    _ ≤ _ := by
      have hLog : 0 ≤ mellinLogBudget q (7 * D) := by
        linarith [mellinLogBudget_ge_ten (q := q) (show 0 < 7 * D by positivity)]
      have hc := mul_le_mul_of_nonneg_right mellin_sampling_coefficient_lt.le
        (show 0 ≤ Real.sqrt D * mellinLogBudget q (7 * D) by positivity)
      simpa only [mul_assoc] using hc

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.mellin_pair_sampling_integral_le
#print axioms GoldbachAudit.PaperA.mellin_pair_sampling_integral_le
