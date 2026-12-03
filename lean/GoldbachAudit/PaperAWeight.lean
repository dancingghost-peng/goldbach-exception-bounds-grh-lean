import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace GoldbachAudit.PaperA

open MeasureTheory Set

/-- The paper's compactly supported weight, in a continuous min/max form. -/
noncomputable def paperWeight (u : ℝ) : ℝ :=
  max 0 (min (4 * u) (min 1 (3 - u)))

theorem paperWeight_continuous : Continuous paperWeight := by
  unfold paperWeight
  fun_prop

theorem paperWeight_nonneg (u : ℝ) : 0 ≤ paperWeight u :=
  le_max_left _ _

theorem paperWeight_le_one (u : ℝ) : paperWeight u ≤ 1 := by
  unfold paperWeight
  exact max_le (by norm_num) ((min_le_right _ _).trans (min_le_left _ _))

theorem paperWeight_zero_left {u : ℝ} (hu : u ≤ 0) : paperWeight u = 0 := by
  unfold paperWeight
  exact max_eq_left ((min_le_left _ _).trans (by linarith))

theorem paperWeight_rising {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    paperWeight u = 4 * u := by
  unfold paperWeight
  rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right (by positivity)]

theorem paperWeight_plateau {u : ℝ} (h0 : 1 / 4 ≤ u) (h1 : u ≤ 2) :
    paperWeight u = 1 := by
  unfold paperWeight
  rw [min_eq_left (by linarith : (1 : ℝ) ≤ 3 - u),
    min_eq_right (by linarith : (1 : ℝ) ≤ 4 * u)]
  norm_num

theorem paperWeight_falling {u : ℝ} (h0 : 2 ≤ u) (h1 : u ≤ 3) :
    paperWeight u = 3 - u := by
  unfold paperWeight
  rw [min_eq_right (by linarith : 3 - u ≤ (1 : ℝ)),
    min_eq_right (by linarith : 3 - u ≤ 4 * u),
    max_eq_right (by linarith : 0 ≤ 3 - u)]

theorem paperWeight_zero_right {u : ℝ} (hu : 3 ≤ u) : paperWeight u = 0 := by
  unfold paperWeight
  exact max_eq_left (((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith))

/-- Exact convolution on the range of target values used in Paper A. -/
theorem paperWeight_convolution {t : ℝ} (ht0 : 1 ≤ t) (ht1 : t ≤ 2) :
    (∫ u in (0 : ℝ)..t, paperWeight u * paperWeight (t - u)) = t - 1 / 4 := by
  have hcont : Continuous (fun u : ℝ => paperWeight u * paperWeight (t - u)) := by
    exact paperWeight_continuous.mul (paperWeight_continuous.comp (continuous_const.sub continuous_id))
  have hleft : (∫ u in (0 : ℝ)..(1 / 4 : ℝ),
      paperWeight u * paperWeight (t - u)) = 1 / 8 := by
    calc
      _ = ∫ u in (0 : ℝ)..(1 / 4 : ℝ), 4 * u := by
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp only
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hu
        rw [paperWeight_rising hu.1 hu.2,
          paperWeight_plateau (by linarith [hu.2]) (by linarith [hu.1]), mul_one]
      _ = 1 / 8 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        norm_num
  have hmiddle : (∫ u in (1 / 4 : ℝ)..(t - 1 / 4),
      paperWeight u * paperWeight (t - u)) = t - 1 / 2 := by
    calc
      _ = ∫ _u in (1 / 4 : ℝ)..(t - 1 / 4), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp only
        rw [uIcc_of_le (by linarith : (1 / 4 : ℝ) ≤ t - 1 / 4)] at hu
        rw [paperWeight_plateau hu.1 (by linarith [hu.2]),
          paperWeight_plateau (by linarith [hu.2]) (by linarith [hu.1]), mul_one]
      _ = t - 1 / 2 := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
  have hright : (∫ u in (t - 1 / 4)..t,
      paperWeight u * paperWeight (t - u)) = 1 / 8 := by
    calc
      _ = ∫ u in (t - 1 / 4)..t, 4 * (t - u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp only
        rw [uIcc_of_le (by linarith : t - 1 / 4 ≤ t)] at hu
        rw [paperWeight_plateau (by linarith [hu.1]) (by linarith [hu.2]),
          paperWeight_rising (by linarith [hu.2]) (by linarith [hu.1]), one_mul]
      _ = 1 / 8 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (f := fun _ : ℝ => t) (g := fun u : ℝ => u)
            (continuous_const.intervalIntegrable _ _)
            (continuous_id.intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_id]
        simp only [smul_eq_mul]
        ring
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 4 : ℝ))
    (hcont.intervalIntegrable (μ := volume) (1 / 4 : ℝ) (t - 1 / 4))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (t - 1 / 4))
    (hcont.intervalIntegrable (μ := volume) (t - 1 / 4) t)
  linarith

/-- The positive continuous main term at every target in the dyadic window. -/
theorem paperWeight_convolution_lower {t : ℝ} (ht0 : 1 ≤ t) (ht1 : t ≤ 2) :
    (3 / 4 : ℝ) ≤ ∫ u in (0 : ℝ)..t, paperWeight u * paperWeight (t - u) := by
  rw [paperWeight_convolution ht0 ht1]
  linarith

/-- Exact squared mass used in the prime-sum and model energy estimates. -/
theorem paperWeight_square_integral :
    (∫ u in (0 : ℝ)..3, paperWeight u ^ 2) = 13 / 6 := by
  have hcont : Continuous (fun u : ℝ => paperWeight u ^ 2) :=
    paperWeight_continuous.pow 2
  have hleft : (∫ u in (0 : ℝ)..(1 / 4 : ℝ), paperWeight u ^ 2) = 1 / 12 := by
    calc
      _ = ∫ u in (0 : ℝ)..(1 / 4 : ℝ), 16 * u ^ 2 := by
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp only
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hu
        rw [paperWeight_rising hu.1 hu.2]
        ring
      _ = 1 / 12 := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        norm_num
  have hmiddle : (∫ u in (1 / 4 : ℝ)..2, paperWeight u ^ 2) = 7 / 4 := by
    calc
      _ = ∫ _u in (1 / 4 : ℝ)..2, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp only
        rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2)] at hu
        rw [paperWeight_plateau hu.1 hu.2]
        norm_num
      _ = 7 / 4 := by norm_num
  have hright : (∫ u in (2 : ℝ)..3, paperWeight u ^ 2) = 1 / 3 := by
    calc
      _ = ∫ u in (2 : ℝ)..3, (9 - 6 * u) + u ^ 2 := by
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp only
        rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hu
        rw [paperWeight_falling hu.1 hu.2]
        ring
      _ = 1 / 3 := by
        rw [intervalIntegral.integral_add (f := fun u : ℝ => 9 - 6 * u)
          (g := fun u : ℝ => u ^ 2)
          ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
          ((continuous_id.pow 2).intervalIntegrable _ _),
          intervalIntegral.integral_sub (f := fun _ : ℝ => 9) (g := fun u : ℝ => 6 * u)
            (continuous_const.intervalIntegrable _ _)
            ((continuous_const.mul continuous_id).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          integral_id, integral_pow]
        norm_num
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 4 : ℝ))
    (hcont.intervalIntegrable (μ := volume) (1 / 4 : ℝ) (2 : ℝ))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (2 : ℝ))
    (hcont.intervalIntegrable (μ := volume) (2 : ℝ) (3 : ℝ))
  linarith

/-- The convolution main term with the paper's original scale and variable. -/
noncomputable def paperMainTerm (X N : ℝ) : ℝ :=
  ∫ v : ℝ, paperWeight (v / X) * paperWeight ((N - v) / X)

theorem paperMainTerm_eq_interval {X N : ℝ} (hX : 0 < X) :
    paperMainTerm X N =
      ∫ v in (0 : ℝ)..N, paperWeight (v / X) * paperWeight ((N - v) / X) := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro v hv
  change paperWeight (v / X) * paperWeight ((N - v) / X) ≠ 0 at hv
  constructor
  · by_contra h
    have hz := paperWeight_zero_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hX.le)
    exact hv (by rw [hz, zero_mul])
  · by_contra h
    have hz := paperWeight_zero_left
      (div_nonpos_of_nonpos_of_nonneg (by linarith : N - v ≤ 0) hX.le)
    exact hv (by rw [hz, mul_zero])

theorem paperMainTerm_value {X N : ℝ} (hX : 0 < X) (hNX : X ≤ N)
    (hN2X : N ≤ 2 * X) : paperMainTerm X N = N - X / 4 := by
  have ht0 : 1 ≤ N / X := (le_div_iff₀ hX).mpr (by simpa using hNX)
  have ht1 : N / X ≤ 2 := (div_le_iff₀ hX).mpr hN2X
  rw [paperMainTerm_eq_interval hX]
  calc
    _ = ∫ v in (0 : ℝ)..N, paperWeight (v / X) * paperWeight (N / X - v / X) := by
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      rw [sub_div]
    _ = X * ∫ u in (0 : ℝ)..(N / X), paperWeight u * paperWeight (N / X - u) := by
      simpa only [zero_div, smul_eq_mul] using
        (intervalIntegral.integral_comp_div
          (fun u : ℝ => paperWeight u * paperWeight (N / X - u)) hX.ne'
          (a := (0 : ℝ)) (b := N))
    _ = X * (N / X - 1 / 4) := by rw [paperWeight_convolution ht0 ht1]
    _ = N - X / 4 := by field_simp

theorem paperMainTerm_lower {X N : ℝ} (hX : 0 < X) (hNX : X ≤ N)
    (hN2X : N ≤ 2 * X) : (3 / 4 : ℝ) * X ≤ paperMainTerm X N := by
  rw [paperMainTerm_value hX hNX hN2X]
  linarith

end GoldbachAudit.PaperA
