import PaperAMellinCauchyWeight
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Actual numerical normalization for the rational-arc constant 37.
No numerical logarithm or asymptotic error bound is supplied as a premise. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Real Finset

namespace GoldbachAudit.PaperA

theorem paperArc_log_lower {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X) :
    (207 / 5 : ℝ) ≤ Real.log X := by
  have hTen : (23 / 10 : ℝ) < Real.log 10 := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hLog := Real.log_le_log (by norm_num : (0 : ℝ) < 10 ^ 18) hX
  rw [Real.log_pow] at hLog
  norm_num at hLog
  linarith

theorem paperArc_log_thirty_three_le : Real.log 33 ≤ 18 / 5 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 33) (by norm_num : (33 : ℝ) ≤ 36)
  have h36 : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (36 : ℝ) = 4 * 9 by norm_num,
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (9 : ℝ) ≠ 0),
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
    norm_num
  rw [h36] at h
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

theorem paperArcSqrtFloor_pos {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X) :
    (0 : ℝ) < (⌊Real.sqrt X⌋₊ : ℝ) := by
  apply Nat.cast_pos.mpr
  apply Nat.floor_pos.mpr
  apply (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ X)).mpr
  norm_num
  linarith

theorem paperArcSqrtFloor_ge_half {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X) :
    Real.sqrt X / 2 ≤ (⌊Real.sqrt X⌋₊ : ℝ) := by
  have hRoot : (2 : ℝ) ≤ Real.sqrt X := by
    apply (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ X)).mpr
    norm_num
    linarith
  have hFloor := Nat.sub_one_lt_floor (Real.sqrt X)
  linarith

theorem paperArcSqrtFloor_add_div_le_three {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X) :
    (⌊Real.sqrt X⌋₊ : ℝ) + X / (⌊Real.sqrt X⌋₊ : ℝ) ≤ 3 * Real.sqrt X := by
  have hX0 : 0 < X := by linarith
  have hQ := paperArcSqrtFloor_ge_half hX
  have hQ0 := paperArcSqrtFloor_pos hX
  have hRoot := Real.sqrt_pos.mpr hX0
  have hDiv : X / (⌊Real.sqrt X⌋₊ : ℝ) ≤ 2 * Real.sqrt X := by
    apply (div_le_iff₀ hQ0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hQ hRoot.le, Real.sq_sqrt hX0.le]
  have hTop := Nat.floor_le (Real.sqrt_nonneg X)
  linarith

theorem paperArc_radial_scale_le {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    {h : ℕ} (hh0 : 1 ≤ h) (hhQ : h ≤ ⌊Real.sqrt X⌋₊) {beta : ℝ}
    (hBeta : |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) :
    (h : ℝ) * (1 + X * |beta|) ≤ 3 * Real.sqrt X := by
  have hX0 : 0 < X := by linarith
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hQ0 := paperArcSqrtFloor_pos hX
  have hMul := mul_le_mul_of_nonneg_left hBeta (by positivity : (0 : ℝ) ≤ (h : ℝ) * X)
  have hEq : (h : ℝ) * X * (1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) =
      X / (⌊Real.sqrt X⌋₊ : ℝ) := by field_simp
  rw [hEq] at hMul
  have hhTop : (h : ℝ) ≤ (⌊Real.sqrt X⌋₊ : ℝ) := Nat.cast_le.mpr hhQ
  nlinarith [paperArcSqrtFloor_add_div_le_three hX]

theorem paperArc_conductor_scale_le {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    {q h : ℕ} (hh0 : 1 ≤ h) (hhQ : h ≤ ⌊Real.sqrt X⌋₊) (hqh : q ≤ h) {beta : ℝ}
    (hBeta : |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) :
    (q : ℝ) * (1 + X * |beta|) ≤ 3 * Real.sqrt X :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqh) (by positivity : 0 ≤ 1 + X * |beta|)).trans
    (paperArc_radial_scale_le hX hh0 hhQ hBeta)

theorem paperArc_logbudget_le {X q D : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    (hq : 0 < q) (hD : 1 ≤ D) (hScale : q * D ≤ 3 * Real.sqrt X) :
    10 + Real.log (q * (4 + 7 * D)) ≤ (5 / 6 : ℝ) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hArg : q * (4 + 7 * D) ≤ 33 * Real.sqrt X := by nlinarith
  have hLog := Real.log_le_log (mul_pos hq (by linarith : 0 < 4 + 7 * D)) hArg
  rw [Real.log_mul (by norm_num : (33 : ℝ) ≠ 0) (Real.sqrt_pos.mpr hX0).ne',
    Real.log_sqrt hX0.le] at hLog
  linarith [paperArc_log_lower hX, paperArc_log_thirty_three_le]

theorem paperArc_mellinLogBudget_le {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    {q h : ℕ} [NeZero q] (hh0 : 1 ≤ h) (hhQ : h ≤ ⌊Real.sqrt X⌋₊) (hqh : q ≤ h)
    {beta : ℝ} (hBeta : |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) :
    mellinLogBudget q (7 * (1 + X * |beta|)) ≤ (5 / 6 : ℝ) * Real.log X := by
  unfold mellinLogBudget
  apply paperArc_logbudget_le hX (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
    (by
      have hX0 : 0 < X := by linarith
      exact le_add_of_nonneg_right (mul_nonneg hX0.le (abs_nonneg beta)))
    (paperArc_conductor_scale_le hX hh0 hhQ hqh hBeta)

theorem paperArc_quarterRoot_ge_tenThousand {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X) :
    (10000 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
  apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 10000)
    (by linarith : 0 ≤ X) (by norm_num : (0 : ℝ) < 4)).mpr
  norm_num [Real.rpow_natCast]
  linarith

theorem paperArc_negativeQuarterRoot_le {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X) :
    X ^ (-1 / 4 : ℝ) ≤ 1 / 10000 := by
  have hX0 : 0 < X := by linarith
  rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hX0.le]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10000)
    (paperArc_quarterRoot_ge_tenThousand hX)

theorem paperArc_log_div_sqrt_le {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X) :
    Real.log X / Real.sqrt X ≤ 1 / 2500 := by
  have hX0 : 0 < X := by linarith
  have hr0 : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hRoot : Real.sqrt X = (X ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, Real.sqrt_eq_rpow]
    norm_num
  have hLog := Real.log_le_rpow_div hX0.le (by norm_num : (0 : ℝ) < 1 / 4)
  calc
    _ ≤ (X ^ (1 / 4 : ℝ) / (1 / 4)) / Real.sqrt X :=
      div_le_div_of_nonneg_right hLog (Real.sqrt_nonneg _)
    _ = 4 / X ^ (1 / 4 : ℝ) := by rw [hRoot]; field_simp
    _ ≤ 1 / 2500 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10000)
        (paperArc_quarterRoot_ge_tenThousand hX)
      calc
        _ = 4 * (1 / X ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 4 * (1 / 10000 : ℝ) := mul_le_mul_of_nonneg_left h (by norm_num)
        _ = 1 / 2500 := by norm_num

theorem paperArc_coefficient_lt_thirtySeven {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X) :
    (44 + 32 * X ^ (-1 / 4 : ℝ)) * (5 / 6 : ℝ) +
      2 * Real.log X / Real.sqrt X < 37 := by
  have hQuarter := paperArc_negativeQuarterRoot_le hX
  have hLog := paperArc_log_div_sqrt_le hX
  have hLog2 : 2 * Real.log X / Real.sqrt X ≤ 2 * (1 / 2500 : ℝ) := by
    calc
      _ = 2 * (Real.log X / Real.sqrt X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLog (by norm_num)
  linarith

theorem paperArc_radial_scale_le_floor_budget {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    {h : ℕ} (hh0 : 1 ≤ h) (hhQ : h ≤ ⌊Real.sqrt X⌋₊) {beta : ℝ}
    (hBeta : |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) :
    (h : ℝ) * (1 + X * |beta|) ≤
      (⌊Real.sqrt X⌋₊ : ℝ) + X / (⌊Real.sqrt X⌋₊ : ℝ) := by
  have hX0 : 0 < X := by linarith
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hQ0 := paperArcSqrtFloor_pos hX
  have hMul := mul_le_mul_of_nonneg_left hBeta (by positivity : (0 : ℝ) ≤ (h : ℝ) * X)
  have hEq : (h : ℝ) * X * (1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) =
      X / (⌊Real.sqrt X⌋₊ : ℝ) := by field_simp
  rw [hEq] at hMul
  have hhTop : (h : ℝ) ≤ (⌊Real.sqrt X⌋₊ : ℝ) := Nat.cast_le.mpr hhQ
  nlinarith

theorem paperArc_primeFactors_log_bound {h : ℕ} (hh : 0 < h) :
    (h.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log h := by
  have hProd : 2 ^ h.primeFactors.card ≤ ∏ p ∈ h.primeFactors, p :=
    Finset.pow_card_le_prod h.primeFactors (fun p : ℕ => p) 2
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hPow : 2 ^ h.primeFactors.card ≤ h :=
    hProd.trans (Nat.le_of_dvd hh (Nat.prod_primeFactors_dvd h))
  have hPowReal : (2 : ℝ) ^ h.primeFactors.card ≤ (h : ℝ) := by exact_mod_cast hPow
  have hLog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hPowReal
  rwa [Real.log_pow] at hLog

theorem paperArc_induction_cost_le_log_sq {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    {h : ℕ} (hh0 : 1 ≤ h) (hhQ : h ≤ ⌊Real.sqrt X⌋₊) :
    (h.primeFactors.card : ℝ) * Real.log (3 * X) ≤ Real.log X ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hLogX := paperArc_log_lower hX
  have hω0 : (0 : ℝ) ≤ h.primeFactors.card := Nat.cast_nonneg _
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hhTop : (h : ℝ) ≤ Real.sqrt X :=
    (Nat.cast_le.mpr hhQ).trans (Nat.floor_le (Real.sqrt_nonneg X))
  have hLogH := Real.log_le_log hh hhTop
  rw [Real.log_sqrt hX0.le] at hLogH
  have hω := paperArc_primeFactors_log_bound (by omega : 0 < h)
  have hLog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hOmega : (h.primeFactors.card : ℝ) ≤ (3 / 4 : ℝ) * Real.log X := by
    nlinarith [mul_le_mul_of_nonneg_left hLog2 hω0]
  have hLog3 : Real.log (3 * X) ≤ (4 / 3 : ℝ) * Real.log X := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hX0.ne']
    linarith [Real.log_three_lt_d9]
  have hBound := mul_le_mul hOmega hLog3
    (Real.log_nonneg (by nlinarith : 1 ≤ 3 * X)) (by nlinarith : 0 ≤ (3 / 4 : ℝ) * Real.log X)
  nlinarith

end GoldbachAudit.PaperA
