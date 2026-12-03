import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.LinearCombination

/-! Differentiating an actual Fourier derivative identity also gives the moment derivative identity. -/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped FourierTransform

namespace GoldbachAudit.PaperA

theorem actualFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (xi : ℝ) :
    𝓕 (fun x : ℝ => c * f x) xi = c * 𝓕 f xi := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem actualFourier_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (xi : ℝ) :
    𝓕 (fun x => f x + g x) xi = 𝓕 f xi + 𝓕 g xi := by
  simp only [Real.fourier_eq, smul_add]
  rw [integral_add]
  · exact (Real.fourierIntegral_convergent_iff xi).mpr hf
  · exact (Real.fourierIntegral_convergent_iff xi).mpr hg

theorem actualFourier_hasDerivAt_moment {f : ℝ → ℂ}
    (hf : Integrable f) (hvf : Integrable (fun x : ℝ => (x : ℂ) * f x)) (xi : ℝ) :
    HasDerivAt (𝓕 f)
      (-((2 * Real.pi : ℂ) * I) * 𝓕 (fun x : ℝ => (x : ℂ) * f x) xi) xi := by
  have hRealMoment : Integrable (fun x : ℝ => x • f x) := by
    simpa only [Complex.real_smul] using hvf
  have h := Real.hasDerivAt_fourier hf hRealMoment xi
  have hFunction : (fun x : ℝ => (-2 * Real.pi * I * (x : ℂ)) • f x) =
      (fun x : ℝ => -((2 * Real.pi : ℂ) * I) * ((x : ℂ) * f x)) := by
    funext x
    simp only [smul_eq_mul]
    ring
  rw [hFunction, actualFourier_const_mul] at h
  exact h

theorem actualFourier_moment_derivative {f h : ℝ → ℂ}
    (hf : Integrable f) (hh : Integrable h)
    (hvf : Integrable (fun x : ℝ => (x : ℂ) * f x))
    (hvh : Integrable (fun x : ℝ => (x : ℂ) * h x))
    (hFourier : ∀ xi : ℝ, 𝓕 h xi = ((2 * Real.pi * xi : ℝ) : ℂ) * I * 𝓕 f xi)
    (xi : ℝ) :
    𝓕 (fun x : ℝ => f x + (x : ℂ) * h x) xi =
      ((2 * Real.pi * xi : ℝ) : ℂ) * I * 𝓕 (fun x : ℝ => (x : ℂ) * f x) xi := by
  have hD_h := actualFourier_hasDerivAt_moment hh hvh xi
  have hD_f := actualFourier_hasDerivAt_moment hf hvf xi
  have hCoeff : HasDerivAt (fun y : ℝ => ((2 * Real.pi * y : ℝ) : ℂ) * I)
      ((2 * Real.pi : ℂ) * I) xi := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one, mul_one] using!
      (Complex.ofRealCLM.hasDerivAt.const_mul (2 * Real.pi : ℂ)).mul_const I
  have hProduct := hCoeff.mul hD_f
  have hFunction : 𝓕 h = fun y : ℝ => ((2 * Real.pi * y : ℝ) : ℂ) * I * 𝓕 f y :=
    funext hFourier
  rw [hFunction] at hD_h
  have hUnique := hD_h.unique hProduct
  rw [actualFourier_add hf hvh]
  have hNonzero : ((2 * Real.pi : ℂ) * I) ≠ 0 := by
    apply mul_ne_zero _ Complex.I_ne_zero
    exact_mod_cast (ne_of_gt (by positivity : 0 < 2 * Real.pi))
  apply mul_left_cancel₀ hNonzero
  linear_combination -hUnique

theorem actualFourier_contDiff_one {f : ℝ → ℂ}
    (hf : Integrable f) (hvf : Integrable (fun x : ℝ => (x : ℂ) * f x)) :
    ContDiff ℝ 1 (𝓕 f) := by
  apply Real.contDiff_fourier
  intro n hn
  have hn' : n ≤ 1 := by exact_mod_cast hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn' with hZero | hOne
  · subst n
    simpa only [pow_zero, one_mul] using hf.norm
  · subst n
    simpa only [pow_one, norm_mul, Complex.norm_real] using hvf.norm

theorem actualFourierTrace_hasDerivAt {f : ℝ → ℂ}
    (hf : Integrable f) (hvf : Integrable (fun x : ℝ => (x : ℂ) * f x)) (t : ℝ) :
    HasDerivAt (fun t : ℝ => 𝓕 f (t / (2 * Real.pi)))
      (-I * 𝓕 (fun x : ℝ => (x : ℂ) * f x) (t / (2 * Real.pi))) t := by
  have hOuter := actualFourier_hasDerivAt_moment hf hvf (t / (2 * Real.pi))
  have hInner := (hasDerivAt_id t).div_const (2 * Real.pi)
  have h := hOuter.scomp t hInner
  convert! h using 1
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp

theorem actualFourierTrace_contDiff_one {f : ℝ → ℂ}
    (hf : Integrable f) (hvf : Integrable (fun x : ℝ => (x : ℂ) * f x)) :
    ContDiff ℝ 1 (fun t : ℝ => 𝓕 f (t / (2 * Real.pi))) :=
  (actualFourier_contDiff_one hf hvf).comp ((contDiff_id).div_const (2 * Real.pi))

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.actualFourier_hasDerivAt_moment
#print axioms GoldbachAudit.PaperA.actualFourier_hasDerivAt_moment
#check GoldbachAudit.PaperA.actualFourier_moment_derivative
#print axioms GoldbachAudit.PaperA.actualFourier_moment_derivative
#check GoldbachAudit.PaperA.actualFourierTrace_hasDerivAt
#print axioms GoldbachAudit.PaperA.actualFourierTrace_hasDerivAt
#check GoldbachAudit.PaperA.actualFourierTrace_contDiff_one
#print axioms GoldbachAudit.PaperA.actualFourierTrace_contDiff_one
