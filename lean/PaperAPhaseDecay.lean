import GoldbachAudit.PaperAWeight
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-!
The Fourier decay of Paper A's actual piecewise linear weight.  The
calculation is by ordinary interval integration, so the corners do not
require a smooth-weight theorem or a distributional derivative assumption.
-/

noncomputable section

open MeasureTheory Set

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem integral_linear_mul_cexp (a b : ℝ) (m d : ℂ) {c : ℂ} (hc : c ≠ 0) :
    (∫ u in a..b, (m * (u : ℂ) + d) * Complex.exp (c * (u : ℂ))) =
      ((m * (b : ℂ) + d) / c - m / c ^ 2) * Complex.exp (c * (b : ℂ)) -
        ((m * (a : ℂ) + d) / c - m / c ^ 2) * Complex.exp (c * (a : ℂ)) := by
  have hderiv (u : ℝ) :
      HasDerivAt
        (fun v : ℝ => ((m * (v : ℂ) + d) / c - m / c ^ 2) *
          Complex.exp (c * (v : ℂ)))
        ((m * (u : ℂ) + d) * Complex.exp (c * (u : ℂ))) u := by
    have hLin : HasDerivAt (fun v : ℝ => (m * (v : ℂ) + d) / c - m / c ^ 2)
        (m / c) u := by
      simpa using ((((hasDerivAt_id (u : ℂ)).comp_ofReal).const_mul m).add_const d).div_const c
        |>.sub_const (m / c ^ 2)
    have hExp : HasDerivAt (fun v : ℝ => Complex.exp (c * (v : ℂ)))
        (c * Complex.exp (c * (u : ℂ))) u := by
      simpa [mul_comm] using (((hasDerivAt_id (u : ℂ)).comp_ofReal).const_mul c).cexp
    convert hLin.mul hExp using 1
    field_simp [hc]
    <;> ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (by apply Continuous.intervalIntegrable; fun_prop)

/-- Exact transform in the normalized u-coordinate, including all corners. -/
theorem paperWeight_cexp_integral {c : ℂ} (hc : c ≠ 0) :
    (∫ u in (0 : ℝ)..3, (paperWeight u : ℂ) * Complex.exp (c * (u : ℂ))) =
      (4 - 4 * Complex.exp (c / 4) - Complex.exp (2 * c) +
        Complex.exp (3 * c)) / c ^ 2 := by
  let f : ℝ → ℂ := fun u => (paperWeight u : ℂ) * Complex.exp (c * (u : ℂ))
  have hcont : Continuous f := by
    dsimp [f]
    exact (Complex.continuous_ofReal.comp paperWeight_continuous).mul (by fun_prop)
  have hRise : (∫ u in (0 : ℝ)..(1 / 4 : ℝ), f u) =
      ((1 / c - 4 / c ^ 2) * Complex.exp (c / 4) + 4 / c ^ 2) := by
    calc
      _ = ∫ u in (0 : ℝ)..(1 / 4 : ℝ),
          ((4 : ℂ) * (u : ℂ) + 0) * Complex.exp (c * (u : ℂ)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hu
        simp [f, paperWeight_rising hu.1 hu.2]
      _ = _ := by
        rw [integral_linear_mul_cexp _ _ _ _ hc]
        simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_zero,
          Complex.ofReal_ofNat, mul_zero, add_zero, Complex.exp_zero, mul_one,
          zero_div, zero_sub]
        ring
  have hPlateau : (∫ u in (1 / 4 : ℝ)..2, f u) =
      (Complex.exp (2 * c) - Complex.exp (c / 4)) / c := by
    calc
      _ = ∫ u in (1 / 4 : ℝ)..2, Complex.exp (c * (u : ℂ)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2)] at hu
        simp [f, paperWeight_plateau hu.1 hu.2]
      _ = _ := by
        rw [integral_exp_mul_complex hc]
        simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
  have hFall : (∫ u in (2 : ℝ)..3, f u) =
      Complex.exp (3 * c) / c ^ 2 -
        (1 / c + 1 / c ^ 2) * Complex.exp (2 * c) := by
    calc
      _ = ∫ u in (2 : ℝ)..3,
          ((-1 : ℂ) * (u : ℂ) + 3) * Complex.exp (c * (u : ℂ)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hu
        simp [f, paperWeight_falling hu.1 hu.2]
        ring
      _ = _ := by
        rw [integral_linear_mul_cexp _ _ _ _ hc]
        simp only [Complex.ofReal_ofNat]
        ring
  have hSplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 4 : ℝ))
    (hcont.intervalIntegrable (μ := volume) (1 / 4 : ℝ) 2)
  have hSplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) 2)
    (hcont.intervalIntegrable (μ := volume) (2 : ℝ) 3)
  change (∫ u in (0 : ℝ)..3, f u) = _
  rw [← hSplit2, ← hSplit1, hRise, hPlateau, hFall]
  field_simp [hc]
  <;> ring

/-- Quadratic Fourier decay with the paper's exact total-variation constant 10. -/
theorem norm_paperWeight_cexp_integral_le {c : ℂ} (hc : c ≠ 0) (hRe : c.re = 0) :
    ‖∫ u in (0 : ℝ)..3, (paperWeight u : ℂ) * Complex.exp (c * (u : ℂ))‖ ≤
      10 / ‖c‖ ^ 2 := by
  rw [paperWeight_cexp_integral hc, norm_div, norm_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg ‖c‖)
  have h1 : ‖Complex.exp (c / 4)‖ = 1 := by simp [Complex.norm_exp, hRe]
  have h2 : ‖Complex.exp (2 * c)‖ = 1 := by simp [Complex.norm_exp, hRe]
  have h3 : ‖Complex.exp (3 * c)‖ = 1 := by simp [Complex.norm_exp, hRe]
  calc
    _ ≤ ‖(4 : ℂ) - 4 * Complex.exp (c / 4) - Complex.exp (2 * c)‖ +
          ‖Complex.exp (3 * c)‖ := norm_add_le _ _
    _ ≤ (‖(4 : ℂ) - 4 * Complex.exp (c / 4)‖ + ‖Complex.exp (2 * c)‖) +
          ‖Complex.exp (3 * c)‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (‖(4 : ℂ)‖ + ‖(4 : ℂ) * Complex.exp (c / 4)‖) +
          ‖Complex.exp (2 * c)‖ + ‖Complex.exp (3 * c)‖ :=
      add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ = 10 := by rw [norm_mul, h1, h2, h3]; norm_num

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperWeight_cexp_integral
#print axioms GoldbachAudit.PaperA.paperWeight_cexp_integral
#check GoldbachAudit.PaperA.norm_paperWeight_cexp_integral_le
#print axioms GoldbachAudit.PaperA.norm_paperWeight_cexp_integral_le
