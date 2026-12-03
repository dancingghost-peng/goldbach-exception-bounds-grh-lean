import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.StripBounds
import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.ExpGrowth
import Mathlib.Analysis.Normed.Group.Bounded

/-!
Growth of the actual archimedean Gamma factor on a pole-free half-plane.
The large-radius estimate is the vendored, proved Stirling bound. The compact
remainder is controlled by continuity of Gamma_R, obtained from its entire
reciprocal. No growth inequality is supplied as an extra hypothesis.
-/

noncomputable section

set_option autoImplicit false

open Complex Set Metric

namespace PaperAGammaGrowth

theorem gammaR_continuousAt_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Complex.Gammaℝ z := by
  have hi : ContinuousAt (fun w : ℂ => (Complex.Gammaℝ w)⁻¹) z :=
    (Complex.differentiable_Gammaℝ_inv z).continuousAt
  have hdouble := hi.inv₀ (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz))
  change ContinuousAt (fun w : ℂ => ((Complex.Gammaℝ w)⁻¹)⁻¹) z at hdouble
  simpa only [inv_inv] using hdouble

theorem gammaR_halfPlane_compact_bound :
    ∃ M : ℝ, ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re → ‖z‖ ≤ 1 →
      ‖Complex.Gammaℝ z‖ ≤ M := by
  let K : Set ℂ := closedBall 0 1 ∩ {z : ℂ | (1 / 2 : ℝ) ≤ z.re}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) (1 : ℝ)).inter_right
      (isClosed_le continuous_const Complex.continuous_re)
  have hcont : ContinuousOn Complex.Gammaℝ K := by
    intro z hz
    have hzre : (1 / 2 : ℝ) ≤ z.re := hz.2
    exact (gammaR_continuousAt_of_re_pos (by linarith)).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨M, ?_⟩
  intro z hz hnorm
  exact hM z ⟨by simpa [mem_closedBall, dist_zero_right] using hnorm, hz⟩

/-- A global half-plane bound with logarithmic growth in the exponent. -/
theorem gammaR_halfPlane_logGrowth :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re →
      ‖Complex.Gammaℝ z‖ ≤
        Real.exp (C * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
  obtain ⟨A, hA, hLarge⟩ := Complex.Gammaℝ.Stirling.bound_re_ge_zero
  obtain ⟨M, hM⟩ := gammaR_halfPlane_compact_bound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := A + (|M| + 1) / Real.log 2 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A ≤ C := by
    have hnonneg : 0 ≤ (|M| + 1) / Real.log 2 := by positivity
    dsimp [C]
    linarith
  have hMC : (|M| + 1) / Real.log 2 ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro z hz
  have hr : 0 ≤ ‖z‖ := norm_nonneg z
  have hlog : Real.log 2 ≤ Real.log (2 + ‖z‖) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogNonneg : 0 ≤ Real.log (2 + ‖z‖) := hlog2.le.trans hlog
  by_cases hnorm : 1 ≤ ‖z‖
  · have hStirling := hLarge z (by linarith) hnorm
    refine hStirling.trans (Real.exp_le_exp.mpr ?_)
    have hlogMono : Real.log (1 + ‖z‖) ≤ Real.log (2 + ‖z‖) :=
      Real.log_le_log (by positivity) (by linarith)
    have hproduct : ‖z‖ * Real.log (1 + ‖z‖) ≤
        (1 + ‖z‖) * Real.log (2 + ‖z‖) :=
      mul_le_mul (by linarith) hlogMono
        (Real.log_nonneg (by linarith)) (by positivity)
    calc
      A * ‖z‖ * Real.log (1 + ‖z‖) =
          A * (‖z‖ * Real.log (1 + ‖z‖)) := by ring
      _ ≤ A * ((1 + ‖z‖) * Real.log (2 + ‖z‖)) :=
        mul_le_mul_of_nonneg_left hproduct hA.le
      _ ≤ C * ((1 + ‖z‖) * Real.log (2 + ‖z‖)) :=
        mul_le_mul_of_nonneg_right hAC (by positivity)
      _ = _ := by ring
  · have hbound : ‖Complex.Gammaℝ z‖ ≤ M := hM z hz (lt_of_not_ge hnorm).le
    have hweight : Real.log 2 ≤ (1 + ‖z‖) * Real.log (2 + ‖z‖) := by
      calc
        Real.log 2 ≤ Real.log (2 + ‖z‖) := hlog
        _ ≤ (1 + ‖z‖) * Real.log (2 + ‖z‖) := by nlinarith
    have hexponent : |M| + 1 ≤ C * (1 + ‖z‖) * Real.log (2 + ‖z‖) := by
      calc
        |M| + 1 = ((|M| + 1) / Real.log 2) * Real.log 2 := by
          field_simp [hlog2.ne']
        _ ≤ C * ((1 + ‖z‖) * Real.log (2 + ‖z‖)) :=
          mul_le_mul hMC hweight hlog2.le hC.le
        _ = _ := by ring
    calc
      ‖Complex.Gammaℝ z‖ ≤ M := hbound
      _ ≤ |M| + 1 := by linarith [le_abs_self M]
      _ ≤ Real.exp (|M| + 1) := Real.le_exp_self _
      _ ≤ _ := Real.exp_le_exp.mpr hexponent

/-- Each positive power margin absorbs the logarithm in the Gamma growth bound. -/
theorem gammaR_halfPlane_growth (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re →
      ‖Complex.Gammaℝ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ((1 : ℝ) + ε)) := by
  obtain ⟨A, hA, hGamma⟩ := gammaR_halfPlane_logGrowth
  let C : ℝ := A * (2 : ℝ) ^ ε / ε
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro z hz
  refine (hGamma z hz).trans (Real.exp_le_exp.mpr ?_)
  have hr : 0 ≤ ‖z‖ := norm_nonneg z
  have hbase : 0 < 1 + ‖z‖ := by positivity
  have hlog : Real.log (2 + ‖z‖) ≤
      ((2 : ℝ) ^ ε / ε) * (1 + ‖z‖) ^ ε := by
    calc
      Real.log (2 + ‖z‖) ≤ (2 + ‖z‖) ^ ε / ε :=
        Real.log_le_rpow_div (by positivity) hε
      _ ≤ (2 * (1 + ‖z‖)) ^ ε / ε :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (by linarith) hε.le) hε.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hbase.le]
        ring
  calc
    A * (1 + ‖z‖) * Real.log (2 + ‖z‖) ≤
        A * (1 + ‖z‖) * (((2 : ℝ) ^ ε / ε) * (1 + ‖z‖) ^ ε) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = C * (1 + ‖z‖) ^ ((1 : ℝ) + ε) := by
      rw [Real.rpow_add hbase, Real.rpow_one]
      dsimp [C]
      ring

end PaperAGammaGrowth
