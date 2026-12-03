import PaperAL1L2Plancherel
import Mathlib.MeasureTheory.Function.L2Space

/-! Weighted Plancherel for the actual Fourier integrals used on a Mellin line. -/

noncomputable section
open MeasureTheory
open scoped FourierTransform
set_option autoImplicit false

namespace GoldbachAudit.PaperA

def mellinFourierTrace (f : ℝ → ℂ) (t : ℝ) : ℂ := 𝓕 f (t / (2 * Real.pi))

theorem mellinFourierTrace_sq_integrable {f : ℝ → ℂ}
    (hf : Integrable f) (hfTwo : MemLp f 2) :
    Integrable (fun t : ℝ => ‖mellinFourierTrace f t‖ ^ 2) :=
  (integral_fourier_memLp_two hf hfTwo).norm.integrable_sq.comp_div
    (by positivity : (2 * Real.pi : ℝ) ≠ 0)

theorem mellinFourierTrace_integral_sq {f : ℝ → ℂ}
    (hf : Integrable f) (hfTwo : MemLp f 2) :
    (∫ t : ℝ, ‖mellinFourierTrace f t‖ ^ 2) =
      2 * Real.pi * (∫ v : ℝ, ‖f v‖ ^ 2) := by
  unfold mellinFourierTrace
  change (∫ t : ℝ, (fun x : ℝ => ‖𝓕 f x‖ ^ 2) (t / (2 * Real.pi))) = _
  rw [Measure.integral_comp_div (fun x : ℝ => ‖𝓕 f x‖ ^ 2) (2 * Real.pi),
    abs_of_pos (by positivity : 0 < 2 * Real.pi),
    smul_eq_mul, integral_norm_fourier_sq_L1_L2 hf hfTwo]

theorem mellinFourierTrace_derivative_sq {f h : ℝ → ℂ}
    (hDeriv : ∀ ξ : ℝ, 𝓕 h ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * 𝓕 f ξ)
    (t : ℝ) :
    ‖mellinFourierTrace h t‖ ^ 2 = t ^ 2 * ‖mellinFourierTrace f t‖ ^ 2 := by
  unfold mellinFourierTrace
  rw [hDeriv]
  have hCancel : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
  rw [hCancel]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    mul_pow, sq_abs]

theorem mellinFourierTrace_weighted_pointwise {f h : ℝ → ℂ} {T : ℝ} (_hT : T ≠ 0)
    (hDeriv : ∀ ξ : ℝ, 𝓕 h ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * 𝓕 f ξ)
    (t : ℝ) :
    (1 + (t / T) ^ 2) * ‖mellinFourierTrace f t‖ ^ 2 =
      ‖mellinFourierTrace f t‖ ^ 2 + T⁻¹ ^ 2 * ‖mellinFourierTrace h t‖ ^ 2 := by
  rw [mellinFourierTrace_derivative_sq hDeriv]
  ring

theorem mellinFourierTrace_weighted_integrable {f h : ℝ → ℂ} {T : ℝ} (hT : T ≠ 0)
    (hf : Integrable f) (hfTwo : MemLp f 2) (hh : Integrable h) (hhTwo : MemLp h 2)
    (hDeriv : ∀ ξ : ℝ, 𝓕 h ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * 𝓕 f ξ) :
    Integrable (fun t : ℝ => (1 + (t / T) ^ 2) * ‖mellinFourierTrace f t‖ ^ 2) := by
  simp_rw [mellinFourierTrace_weighted_pointwise hT hDeriv]
  exact (mellinFourierTrace_sq_integrable hf hfTwo).add
    ((mellinFourierTrace_sq_integrable hh hhTwo).const_mul _)

theorem mellinFourierTrace_weighted_integral {f h : ℝ → ℂ} {T : ℝ} (hT : T ≠ 0)
    (hf : Integrable f) (hfTwo : MemLp f 2) (hh : Integrable h) (hhTwo : MemLp h 2)
    (hDeriv : ∀ ξ : ℝ, 𝓕 h ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * 𝓕 f ξ) :
    (∫ t : ℝ, (1 + (t / T) ^ 2) * ‖mellinFourierTrace f t‖ ^ 2) =
      2 * Real.pi * ((∫ v : ℝ, ‖f v‖ ^ 2) + T⁻¹ ^ 2 * (∫ v : ℝ, ‖h v‖ ^ 2)) := by
  simp_rw [mellinFourierTrace_weighted_pointwise hT hDeriv]
  rw [integral_add (mellinFourierTrace_sq_integrable hf hfTwo)
    ((mellinFourierTrace_sq_integrable hh hhTwo).const_mul _), integral_const_mul,
    mellinFourierTrace_integral_sq hf hfTwo, mellinFourierTrace_integral_sq hh hhTwo]
  ring

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.mellinFourierTrace_weighted_integral
#print axioms GoldbachAudit.PaperA.mellinFourierTrace_weighted_integral
