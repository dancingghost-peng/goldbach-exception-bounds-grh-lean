import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The positively oriented rectangular boundary integral and its elementary
single-pole normalization.  This supplies the 2*pi*i normalization needed
when subtracting logarithmic-derivative principal parts.
-/

noncomputable section

open Complex MeasureTheory

set_option autoImplicit false

namespace PaperARectanglePoleKernel

def rectangleBoundary (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) -
    (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
    I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

theorem unit_pole_pairing (t : ℝ) :
    ((t : ℂ) - I)⁻¹ - ((t : ℂ) + I)⁻¹ +
      I * ((1 : ℂ) + (t : ℂ) * I)⁻¹ - I * ((-1 : ℂ) + (t : ℂ) * I)⁻¹ =
        ((4 / (1 + t ^ 2) : ℝ) : ℂ) * I := by
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im]
  <;> ring_nf

theorem continuous_horizontal_inverse (a : ℝ) (ha : a ≠ 0) :
    Continuous (fun t : ℝ => ((t : ℂ) + (a : ℂ) * I)⁻¹) := by
  apply Continuous.inv₀ (by fun_prop)
  intro t h
  have hIm := congrArg Complex.im h
  simp at hIm
  exact ha hIm

theorem continuous_vertical_inverse (a : ℝ) (ha : a ≠ 0) :
    Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I)⁻¹) := by
  apply Continuous.inv₀ (by fun_prop)
  intro t h
  have hRe := congrArg Complex.re h
  simp at hRe
  exact ha hRe

theorem unit_square_pole_integral :
    rectangleBoundary (fun z : ℂ => z⁻¹) (-1 - I) (1 + I) =
      (2 * Real.pi : ℂ) * I := by
  let b : ℝ → ℂ := fun t => ((t : ℂ) - I)⁻¹
  let u : ℝ → ℂ := fun t => ((t : ℂ) + I)⁻¹
  let r : ℝ → ℂ := fun t => ((1 : ℂ) + (t : ℂ) * I)⁻¹
  let l : ℝ → ℂ := fun t => ((-1 : ℂ) + (t : ℂ) * I)⁻¹
  have hb : IntervalIntegrable b volume (-1) 1 := by
    have h := continuous_horizontal_inverse (-1) (by norm_num)
    simpa only [b, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, sub_eq_add_neg] using
      h.intervalIntegrable (-1) 1
  have hu : IntervalIntegrable u volume (-1) 1 := by
    simpa only [u, Complex.ofReal_one, one_mul] using
      (continuous_horizontal_inverse 1 (by norm_num)).intervalIntegrable (-1) 1
  have hr : IntervalIntegrable r volume (-1) 1 := by
    simpa only [r, Complex.ofReal_one] using
      (continuous_vertical_inverse 1 (by norm_num)).intervalIntegrable (-1) 1
  have hl : IntervalIntegrable l volume (-1) 1 := by
    simpa only [l, Complex.ofReal_neg, Complex.ofReal_one] using
      (continuous_vertical_inverse (-1) (by norm_num)).intervalIntegrable (-1) 1
  have hExpression : rectangleBoundary (fun z : ℂ => z⁻¹) (-1 - I) (1 + I) =
      (∫ t in (-1 : ℝ)..1, b t) - (∫ t in (-1 : ℝ)..1, u t) +
        I * (∫ t in (-1 : ℝ)..1, r t) - I * (∫ t in (-1 : ℝ)..1, l t) := by
    simp [rectangleBoundary, b, u, r, l, sub_eq_add_neg]
  rw [hExpression]
  calc
    _ = ∫ t in (-1 : ℝ)..1, b t - u t + I * r t - I * l t := by
      rw [intervalIntegral.integral_sub ((hb.sub hu).add (hr.const_mul I)) (hl.const_mul I),
        intervalIntegral.integral_add (hb.sub hu) (hr.const_mul I),
        intervalIntegral.integral_sub hb hu,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = ∫ t in (-1 : ℝ)..1, ((4 / (1 + t ^ 2) : ℝ) : ℂ) * I := by
      apply intervalIntegral.integral_congr
      intro t _
      exact unit_pole_pairing t
    _ = (2 * Real.pi : ℂ) * I := by
      rw [intervalIntegral.integral_mul_const]
      have hReal : (∫ t in (-1 : ℝ)..1, (4 / (1 + t ^ 2) : ℝ)) = 2 * Real.pi := by
        simp only [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq]
        simp only [Real.arctan_one, Real.arctan_neg]
        ring
      have hCast := intervalIntegral.integral_ofReal
        (f := fun t : ℝ => 4 / (1 + t ^ 2)) (a := (-1 : ℝ)) (b := 1) (μ := volume)
      rw [hCast, hReal]
      push_cast
      rfl

theorem horizontal_affine_pole_integral (rho : ℂ) {r : ℝ} (hr : r ≠ 0)
    (a b c : ℝ) :
    (∫ x in (rho.re + r * a)..(rho.re + r * b),
      ((x : ℂ) + ((rho.im + r * c : ℝ) : ℂ) * I - rho)⁻¹) =
      ∫ t in a..b, ((t : ℂ) + (c : ℂ) * I)⁻¹ := by
  rw [← intervalIntegral.smul_integral_comp_add_mul
    (fun x : ℝ => ((x : ℂ) + ((rho.im + r * c : ℝ) : ℂ) * I - rho)⁻¹) r rho.re]
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  have hFactor : (((rho.re + r * t : ℝ) : ℂ) +
      ((rho.im + r * c : ℝ) : ℂ) * I - rho) =
        (r : ℂ) * ((t : ℂ) + (c : ℂ) * I) := by
    nth_rw 3 [← Complex.re_add_im rho]
    push_cast
    ring
  dsimp only
  rw [Complex.real_smul, hFactor, mul_inv_rev]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  calc
    _ = ((r : ℂ) * (r : ℂ)⁻¹) * ((t : ℂ) + (c : ℂ) * I)⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hrC, one_mul]

theorem vertical_affine_pole_integral (rho : ℂ) {r : ℝ} (hr : r ≠ 0)
    (a b c : ℝ) :
    (∫ y in (rho.im + r * a)..(rho.im + r * b),
      (((rho.re + r * c : ℝ) : ℂ) + (y : ℂ) * I - rho)⁻¹) =
      ∫ t in a..b, ((c : ℂ) + (t : ℂ) * I)⁻¹ := by
  rw [← intervalIntegral.smul_integral_comp_add_mul
    (fun y : ℝ => (((rho.re + r * c : ℝ) : ℂ) + (y : ℂ) * I - rho)⁻¹) r rho.im]
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  have hFactor : (((rho.re + r * c : ℝ) : ℂ) +
      ((rho.im + r * t : ℝ) : ℂ) * I - rho) =
        (r : ℂ) * ((c : ℂ) + (t : ℂ) * I) := by
    nth_rw 3 [← Complex.re_add_im rho]
    push_cast
    ring
  dsimp only
  rw [Complex.real_smul, hFactor, mul_inv_rev]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  calc
    _ = ((r : ℂ) * (r : ℂ)⁻¹) * ((c : ℂ) + (t : ℂ) * I)⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hrC, one_mul]

theorem rectangleBoundary_affine_pole (rho : ℂ) {r : ℝ} (hr : r ≠ 0) (z w : ℂ) :
    rectangleBoundary (fun s : ℂ => (s - rho)⁻¹)
      (rho + (r : ℂ) * z) (rho + (r : ℂ) * w) =
        rectangleBoundary (fun s : ℂ => s⁻¹) z w := by
  unfold rectangleBoundary
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
  rw [horizontal_affine_pole_integral rho hr, horizontal_affine_pole_integral rho hr,
    vertical_affine_pole_integral rho hr, vertical_affine_pole_integral rho hr]

/-- The single-pole residue normalization on any centered positive square. -/
theorem centered_square_pole_integral (rho : ℂ) {r : ℝ} (hr : 0 < r) :
    rectangleBoundary (fun s : ℂ => (s - rho)⁻¹)
      (rho - (r : ℂ) - (r : ℂ) * I) (rho + (r : ℂ) + (r : ℂ) * I) =
        (2 * Real.pi : ℂ) * I := by
  have h := rectangleBoundary_affine_pole rho hr.ne' (-1 - I) (1 + I)
  have hLeft : rho + (r : ℂ) * (-1 - I) = rho - (r : ℂ) - (r : ℂ) * I := by ring
  have hRight : rho + (r : ℂ) * (1 + I) = rho + (r : ℂ) + (r : ℂ) * I := by ring
  rw [hLeft, hRight] at h
  exact h.trans unit_square_pole_integral

end PaperARectanglePoleKernel

#check PaperARectanglePoleKernel.unit_square_pole_integral
#print axioms PaperARectanglePoleKernel.unit_square_pole_integral
#check PaperARectanglePoleKernel.centered_square_pole_integral
#print axioms PaperARectanglePoleKernel.centered_square_pole_integral
