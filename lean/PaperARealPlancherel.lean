import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Real-line Fourier energy for the continuous, integrable weight used in
Paper A.  The general lemma below uses Fubini and the actual integral
Fourier inversion theorem.  In particular, it does not identify an
arbitrary pointwise integral with an L2 transform by assumption.
-/

noncomputable section

open MeasureTheory Set
open scoped FourierTransform

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem integrable_of_bounded_quadratic_decay {f : ℝ → ℂ} (hf : Continuous f)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hBound : ∀ t, ‖f t‖ ≤ A)
    (hDecay : ∀ t, t ≠ 0 → ‖f t‖ ≤ C / t ^ 2) : Integrable f := by
  apply (integrable_inv_one_add_sq.const_mul (2 * (A + C))).mono'
    hf.aestronglyMeasurable
  filter_upwards with t
  have ht : 0 < 1 + t ^ 2 := by positivity
  change ‖f t‖ ≤ 2 * (A + C) * (1 + t ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ ht]
  by_cases hSmall : t ^ 2 ≤ 1
  · nlinarith [hBound t, sq_nonneg t]
  · have ht0 : t ≠ 0 := by intro hz; subst t; norm_num at hSmall
    have hD := (le_div_iff₀ (sq_pos_of_ne_zero ht0)).1 (hDecay t ht0)
    nlinarith [norm_nonneg (f t), hBound t]

/-- Plancherel for the pointwise integral transform of a continuous L1
function whose transform is L1.  All Fourier transforms in this statement
are actual integrals. -/
theorem integral_norm_fourier_sq_of_integrable {f : ℝ → ℂ}
    (hCont : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    (∫ t : ℝ, ‖𝓕 f t‖ ^ 2) = ∫ u : ℝ, ‖f u‖ ^ 2 := by
  have hInv : 𝓕⁻ (𝓕 f) = f := hCont.fourierInv_fourier_eq hf hF
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (M := innerSL ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hF
  have hFlip : VectorFourier.fourierIntegral Real.fourierChar volume
      (-(innerₗ ℝ).flip) (𝓕 f) = 𝓕⁻ (𝓕 f) := by
    funext u
    simp only [Real.fourierInv_eq, VectorFourier.fourierIntegral,
      LinearMap.neg_apply, neg_neg, LinearMap.flip_apply]
    congr 1
    funext t
    rw [real_inner_comm]
    rfl
  rw [hFlip, hInv] at h
  change (∫ t : ℝ, innerSL ℂ (𝓕 f t) (𝓕 f t)) =
    ∫ u : ℝ, innerSL ℂ (f u) (f u) at h
  simp only [innerSL_apply_apply, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, integral_ofReal] at h
  exact Complex.ofReal_injective h

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.integral_norm_fourier_sq_of_integrable
#print axioms GoldbachAudit.PaperA.integral_norm_fourier_sq_of_integrable
