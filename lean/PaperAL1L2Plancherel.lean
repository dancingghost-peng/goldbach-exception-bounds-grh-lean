import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
The integral Fourier transform agrees almost everywhere with Mathlib's
L2 isometry for every L1 intersect L2 function.  This bridge also applies
to the piecewise derivatives of the Mellin weight, which need not be
continuous at their finitely many corners.
-/

noncomputable section

open MeasureTheory Set
open scoped FourierTransform ENNReal

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem fourier_toLp_ae_eq_integral {f : ℝ → ℂ} (hf : Integrable f) (hTwo : MemLp f 2) :
    (⇑(𝓕 (hTwo.toLp f) : Lp (α := ℝ) ℂ 2)) =ᵐ[volume] 𝓕 f := by
  let u : Lp (α := ℝ) ℂ 2 := 𝓕 (hTwo.toLp f)
  have hFourierContinuous : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hFourierTop : MemLp (𝓕 f) ∞ :=
    memLp_top_of_bound hFourierContinuous.aestronglyMeasurable (∫ x : ℝ, ‖f x‖)
      (Filter.Eventually.of_forall (Real.norm_fourier_le_integral_norm f))
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable (by norm_num))
    (hFourierTop.locallyIntegrable (by simp))
  intro g hg hgc
  have hComplexSupport : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hComplexSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg
  let gc : SchwartzMap ℝ ℂ := hComplexSupport.toSchwartzMap hComplexSmooth
  have hDistribution := congrArg (fun d : TemperedDistribution ℝ ℂ => d gc)
    (Lp.fourier_toTemperedDistribution_eq (hTwo.toLp f))
  have hPair : (∫ x : ℝ, (𝓕 gc x) * (hTwo.toLp f) x) = ∫ x : ℝ, gc x * u x := by
    simpa only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      smul_eq_mul] using hDistribution
  have hFlip : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext
    simp only [LinearMap.flip_apply]
  have hSwap : (∫ x : ℝ, 𝓕 (gc : ℝ → ℂ) x * f x) =
      ∫ x : ℝ, gc x * 𝓕 f x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (L := innerₗ ℝ) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner gc.integrable hf
    simpa only [hFlip, smul_eq_mul, Real.fourier_eq, VectorFourier.fourierIntegral,
      innerₗ_apply_apply] using h
  calc
    _ = ∫ x : ℝ, gc x * u x := by
      apply integral_congr_ae
      filter_upwards with x
      simp [gc, Function.comp_def, Complex.real_smul]
    _ = ∫ x : ℝ, (𝓕 gc x) * (hTwo.toLp f) x := hPair.symm
    _ = ∫ x : ℝ, 𝓕 (gc : ℝ → ℂ) x * f x := by
      apply integral_congr_ae
      filter_upwards [hTwo.coeFn_toLp] with x hx
      rw [hx]
      rfl
    _ = ∫ x : ℝ, gc x * 𝓕 f x := hSwap
    _ = ∫ x : ℝ, g x • 𝓕 f x := by
      apply integral_congr_ae
      filter_upwards with x
      simp [gc, Function.comp_def, Complex.real_smul]

theorem integral_fourier_memLp_two {f : ℝ → ℂ} (hf : Integrable f) (hTwo : MemLp f 2) :
    MemLp (𝓕 f) 2 :=
  (memLp_congr_ae (p := 2) (μ := volume) (fourier_toLp_ae_eq_integral hf hTwo)).1
    (Lp.memLp (𝓕 (hTwo.toLp f) : Lp ℂ 2 (volume : Measure ℝ)))

/-- Plancherel for actual Fourier integrals, with only L1 and L2 membership. -/
theorem integral_norm_fourier_sq_L1_L2 {f : ℝ → ℂ}
    (hf : Integrable f) (hTwo : MemLp f 2) :
    (∫ t : ℝ, ‖𝓕 f t‖ ^ 2) = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let v : Lp (α := ℝ) ℂ 2 := hTwo.toLp f
  let u : Lp (α := ℝ) ℂ 2 := 𝓕 v
  have hAe : (u : ℝ → ℂ) =ᵐ[volume] 𝓕 f := fourier_toLp_ae_eq_integral hf hTwo
  have hEq := Lp.inner_fourier_eq v v
  have hInner : (∫ t : ℝ, inner ℂ (u t) (u t)) =
      ∫ x : ℝ, inner ℂ (v x) (v x) := hEq
  have hClassical : (∫ t : ℝ, ((‖𝓕 f t‖ : ℝ) : ℂ) ^ 2) =
      ∫ x : ℝ, ((‖f x‖ : ℝ) : ℂ) ^ 2 := by
    calc
      _ = ∫ t : ℝ, inner ℂ (u t) (u t) := by
        apply integral_congr_ae
        filter_upwards [hAe] with t ht
        rw [ht, inner_self_eq_norm_sq_to_K]
        rfl
      _ = ∫ x : ℝ, inner ℂ (v x) (v x) := hInner
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hTwo.coeFn_toLp] with x hx
        change inner ℂ ((hTwo.toLp f) x) ((hTwo.toLp f) x) = _
        rw [hx, inner_self_eq_norm_sq_to_K]
        rfl
  simp only [← Complex.ofReal_pow, integral_complex_ofReal] at hClassical
  exact Complex.ofReal_injective hClassical

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.fourier_toLp_ae_eq_integral
#print axioms GoldbachAudit.PaperA.fourier_toLp_ae_eq_integral
#check GoldbachAudit.PaperA.integral_norm_fourier_sq_L1_L2
#print axioms GoldbachAudit.PaperA.integral_norm_fourier_sq_L1_L2
