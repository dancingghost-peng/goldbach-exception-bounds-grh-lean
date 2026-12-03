import PaperAArcNumericalBounds
import Mathlib.Data.Nat.Totient

/-! Final primitive-character and induction-cost normalization for 37. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Real

namespace GoldbachAudit.PaperA

theorem paperArc_sqrt_totient_add_one_le {h : ℕ} (hh : 1 ≤ h) :
    Real.sqrt (Nat.totient h) + 1 ≤ 2 * Real.sqrt (h : ℝ) := by
  have hPhi : (Nat.totient h : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr (Nat.totient_le h)
  have hRoot : (1 : ℝ) ≤ Real.sqrt (h : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg h)).mpr
    norm_num
    exact_mod_cast hh
  linarith [Real.sqrt_le_sqrt hPhi]

theorem paperArc_sqrt_product {X D : ℝ} (hX : 0 ≤ X) (h : ℕ) :
    Real.sqrt ((h : ℝ) * X * D) =
      Real.sqrt (h : ℝ) * Real.sqrt X * Real.sqrt D := by
  rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hX), Real.sqrt_mul (Nat.cast_nonneg _)]

theorem paperArc_inductionCost_le_scaled {X D : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    (hD : 1 ≤ D) {h : ℕ} (hh0 : 1 ≤ h) (hhQ : h ≤ ⌊Real.sqrt X⌋₊) :
    ((h.primeFactors.card : ℝ) * Real.log (3 * X)) * (Real.sqrt (Nat.totient h) + 1) ≤
      (2 * Real.log X / Real.sqrt X) * (Real.sqrt ((h : ℝ) * X * D) * Real.log X) := by
  have hX0 : 0 < X := by linarith
  have hS : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hRootD : (1 : ℝ) ≤ Real.sqrt D := by
    apply (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ D)).mpr
    simpa using hD
  calc
    _ ≤ Real.log X ^ 2 * (2 * Real.sqrt (h : ℝ)) :=
      mul_le_mul (paperArc_induction_cost_le_log_sq hX hh0 hhQ)
        (paperArc_sqrt_totient_add_one_le hh0) (by positivity) (sq_nonneg _)
    _ ≤ (Real.log X ^ 2 * (2 * Real.sqrt (h : ℝ))) * Real.sqrt D :=
      le_mul_of_one_le_right (by positivity) hRootD
    _ = _ := by
      rw [paperArc_sqrt_product hX0.le h]
      field_simp

theorem paperArc_inductionCost_normalized_le {X D : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    (hD : 1 ≤ D) {h : ℕ} (hh0 : 1 ≤ h) (hhQ : h ≤ ⌊Real.sqrt X⌋₊) :
    (((h.primeFactors.card : ℝ) * Real.log (3 * X)) * (Real.sqrt (Nat.totient h) + 1)) /
      (Real.sqrt ((h : ℝ) * X * D) * Real.log X) ≤ 2 * Real.log X / Real.sqrt X := by
  have hX0 : 0 < X := by linarith
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hL : 0 < Real.log X := by linarith [paperArc_log_lower hX]
  apply (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by positivity : 0 < (h : ℝ) * X * D)) hL)).mpr
  exact paperArc_inductionCost_le_scaled hX hD hh0 hhQ

theorem paperArc_primitiveCoefficient_budget {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    {q h : ℕ} [NeZero q] (hh0 : 1 ≤ h) (hhQ : h ≤ ⌊Real.sqrt X⌋₊) (hqh : q ≤ h)
    {beta : ℝ} (hBeta : |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) :
    Real.sqrt (Nat.totient h) *
      ((44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|)) *
        mellinLogBudget q (7 * (1 + X * |beta|))) ≤
      ((44 + 32 * X ^ (-1 / 4 : ℝ)) * (5 / 6 : ℝ)) *
        (Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X) := by
  have hX0 : 0 < X := by linarith
  have hD : 1 ≤ 1 + X * |beta| := le_add_of_nonneg_right (mul_nonneg hX0.le (abs_nonneg _))
  have hB0 : 0 ≤ mellinLogBudget q (7 * (1 + X * |beta|)) := by
    linarith [mellinLogBudget_ge_ten (q := q) (by positivity : 0 < 7 * (1 + X * |beta|))]
  have hPhi : Real.sqrt (Nat.totient h) ≤ Real.sqrt (h : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.totient_le h))
  have hMultiply := mul_le_mul hPhi (paperArc_mellinLogBudget_le hX hh0 hhQ hqh hBeta)
    hB0 (Real.sqrt_nonneg _)
  calc
    _ = ((44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|))) *
        (Real.sqrt (Nat.totient h) * mellinLogBudget q (7 * (1 + X * |beta|))) := by ring
    _ ≤ ((44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|))) *
        (Real.sqrt (h : ℝ) * ((5 / 6 : ℝ) * Real.log X)) :=
      mul_le_mul_of_nonneg_left hMultiply (by positivity)
    _ = _ := by
      rw [paperArc_sqrt_product hX0.le h, Real.sqrt_mul hX0.le]
      ring

theorem paperArc_total_scalar_budget_lt_thirtySeven {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    {q h : ℕ} [NeZero q] (hh0 : 1 ≤ h) (hhQ : h ≤ ⌊Real.sqrt X⌋₊) (hqh : q ≤ h)
    {beta : ℝ} (hBeta : |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) :
    Real.sqrt (Nat.totient h) *
      ((44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|)) *
        mellinLogBudget q (7 * (1 + X * |beta|))) +
      ((h.primeFactors.card : ℝ) * Real.log (3 * X)) * (Real.sqrt (Nat.totient h) + 1) <
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hD : 1 ≤ 1 + X * |beta| := le_add_of_nonneg_right (mul_nonneg hX0.le (abs_nonneg _))
  have hL : 0 < Real.log X := by linarith [paperArc_log_lower hX]
  have hScale : 0 < Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hL
  calc
    _ ≤ (((44 + 32 * X ^ (-1 / 4 : ℝ)) * (5 / 6 : ℝ)) *
        (Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X)) +
        ((2 * Real.log X / Real.sqrt X) * (Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X)) :=
      add_le_add (paperArc_primitiveCoefficient_budget hX hh0 hhQ hqh hBeta)
        (paperArc_inductionCost_le_scaled hX hD hh0 hhQ)
    _ = ((44 + 32 * X ^ (-1 / 4 : ℝ)) * (5 / 6 : ℝ) + 2 * Real.log X / Real.sqrt X) *
        (Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X) := by ring
    _ < 37 * (Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X) :=
      mul_lt_mul_of_pos_right (paperArc_coefficient_lt_thirtySeven hX) hScale
    _ = _ := by ring

end GoldbachAudit.PaperA
