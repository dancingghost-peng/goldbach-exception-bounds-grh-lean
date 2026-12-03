import GoldbachAudit.PaperAPrimeSum
import Mathlib.Analysis.Fourier.FourierTransform

set_option autoImplicit false

open MeasureTheory Set
open scoped FourierTransform

namespace GoldbachAudit.PaperA

/-- The actual weight on the real line at the paper's scale. -/
noncomputable def scaledPaperWeight (X v : ℝ) : ℂ :=
  (paperWeight (v / X) : ℂ)

theorem scaledPaperWeight_continuous (X : ℝ) : Continuous (scaledPaperWeight X) :=
  Complex.continuous_ofReal.comp (paperWeight_continuous.comp (continuous_id.div_const X))

theorem scaledPaperWeight_hasCompactSupport {X : ℝ} (hX : 0 < X) :
    HasCompactSupport (scaledPaperWeight X) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 3 * X))
  intro v hv
  change (paperWeight (v / X) : ℂ) ≠ 0 at hv
  constructor
  · by_contra h
    have hz := paperWeight_zero_left
      (div_nonpos_of_nonpos_of_nonneg (by linarith : v ≤ 0) hX.le)
    exact hv (by simp [hz])
  · by_contra h
    have hz := paperWeight_zero_right
      ((le_div_iff₀ hX).mpr (by linarith : 3 * X ≤ v))
    exact hv (by simp [hz])

theorem scaledPaperWeight_memLp {X : ℝ} (hX : 0 < X) (p : ENNReal) :
    MemLp (scaledPaperWeight X) p volume :=
  (scaledPaperWeight_continuous X).memLp_of_hasCompactSupport
    (scaledPaperWeight_hasCompactSupport hX)

theorem scaledPaperWeight_integrable {X : ℝ} (hX : 0 < X) :
    Integrable (scaledPaperWeight X) volume :=
  (scaledPaperWeight_continuous X).integrable_of_hasCompactSupport
    (scaledPaperWeight_hasCompactSupport hX)

/-- The full real-line squared mass includes the original scale factor X. -/
theorem scaledPaperWeight_square_integral {X : ℝ} (hX : 0 < X) :
    (∫ v : ℝ, ‖scaledPaperWeight X v‖ ^ 2) = 13 * X / 6 := by
  have hsupport : Function.support (fun v : ℝ => paperWeight (v / X) ^ 2) ⊆
      Ioc 0 (3 * X) := by
    intro v hv
    change paperWeight (v / X) ^ 2 ≠ 0 at hv
    constructor
    · by_contra h
      have hz := paperWeight_zero_left
        (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hX.le)
      exact hv (by rw [hz]; norm_num)
    · by_contra h
      have hz := paperWeight_zero_right
        ((le_div_iff₀ hX).mpr (by linarith : 3 * X ≤ v))
      exact hv (by rw [hz]; norm_num)
  calc
    _ = ∫ v : ℝ, paperWeight (v / X) ^ 2 := by
      apply integral_congr_ae
      filter_upwards with v
      simp [scaledPaperWeight, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = ∫ v in (0 : ℝ)..(3 * X), paperWeight (v / X) ^ 2 :=
      (intervalIntegral.integral_eq_integral_of_support_subset hsupport).symm
    _ = X * ∫ u in (0 : ℝ)..3, paperWeight u ^ 2 := by
      simpa only [zero_div, mul_div_cancel_right₀ 3 hX.ne', smul_eq_mul] using
        (intervalIntegral.integral_comp_div (fun u : ℝ => paperWeight u ^ 2)
          hX.ne' (a := (0 : ℝ)) (b := 3 * X))
    _ = 13 * X / 6 := by rw [paperWeight_square_integral]; ring

/-- The paper uses the positive sign in the Fourier phase. -/
noncomputable def continuousPaperKernel (X β : ℝ) : ℂ :=
  𝓕⁻ (scaledPaperWeight X) β

theorem continuousPaperKernel_eq_integral (X β : ℝ) :
    continuousPaperKernel X β = ∫ v : ℝ,
      (paperWeight (v / X) : ℂ) *
        Complex.exp (((2 * Real.pi * β * v : ℝ) : ℂ) * Complex.I) := by
  unfold continuousPaperKernel
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with v
  simp only [scaledPaperWeight, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_assoc]
  exact mul_comm _ _

/-- The positive Fourier kernel agrees with the paper's scaled interval formula. -/
theorem continuousPaperKernel_eq_scaled_interval {X : ℝ} (hX : 0 < X) (β : ℝ) :
    continuousPaperKernel X β = (X : ℂ) *
      ∫ u in (0 : ℝ)..3, (paperWeight u : ℂ) *
        Complex.exp (((2 * Real.pi * β * (X * u) : ℝ) : ℂ) * Complex.I) := by
  have hsupport : Function.support (fun v : ℝ =>
      (paperWeight (v / X) : ℂ) *
        Complex.exp (((2 * Real.pi * β * v : ℝ) : ℂ) * Complex.I)) ⊆ Ioc 0 (3 * X) := by
    intro v hv
    change (paperWeight (v / X) : ℂ) *
      Complex.exp (((2 * Real.pi * β * v : ℝ) : ℂ) * Complex.I) ≠ 0 at hv
    constructor
    · by_contra h
      have hz := paperWeight_zero_left
        (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hX.le)
      exact hv (by simp [hz])
    · by_contra h
      have hz := paperWeight_zero_right
        ((le_div_iff₀ hX).mpr (by linarith : 3 * X ≤ v))
      exact hv (by simp [hz])
  rw [continuousPaperKernel_eq_integral,
    ← intervalIntegral.integral_eq_integral_of_support_subset hsupport]
  calc
    _ = ∫ v in (0 : ℝ)..(3 * X), (paperWeight (v / X) : ℂ) *
        Complex.exp (((2 * Real.pi * β * (X * (v / X)) : ℝ) : ℂ) * Complex.I) := by
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      rw [mul_div_cancel₀ v hX.ne']
    _ = _ := by
      simpa only [zero_div, mul_div_cancel_right₀ 3 hX.ne', Complex.real_smul] using
        (intervalIntegral.integral_comp_div
          (fun u : ℝ => (paperWeight u : ℂ) *
            Complex.exp (((2 * Real.pi * β * (X * u) : ℝ) : ℂ) * Complex.I))
          hX.ne' (a := (0 : ℝ)) (b := 3 * X))

end GoldbachAudit.PaperA
