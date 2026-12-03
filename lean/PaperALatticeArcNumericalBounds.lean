import PaperAArcConstantBudget

/-! The same constant 37 under the lattice hypothesis h D ≤ sqrt (2 X).
The denominator is allowed to exceed floor (sqrt X). -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Real

namespace GoldbachAudit.PaperA

theorem paperLatticeArc_log_lower {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    (42 : ℝ) ≤ Real.log X := by
  have hLog := Real.log_le_log (by norm_num : (0 : ℝ) < 2 * 10 ^ 18) hX
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (10 ^ 18 : ℝ) ≠ 0),
    Real.log_pow, Real.log_ten_eq] at hLog
  norm_num at hLog
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

theorem paperLatticeArc_sqrt_two_scale {X : ℝ} (_hX : 0 ≤ X) :
    Real.sqrt (2 * X) ≤ 3 * Real.sqrt X := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hTwo : Real.sqrt 2 ≤ (3 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact mul_le_mul_of_nonneg_right hTwo (Real.sqrt_nonneg _)

theorem paperLatticeArc_induction_cost_le_log_sq {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) {h : ℕ} (hh0 : 1 ≤ h)
    (hhScale : (h : ℝ) ≤ Real.sqrt (2 * X)) :
    (h.primeFactors.card : ℝ) * Real.log (3 * X) ≤ Real.log X ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hL := paperLatticeArc_log_lower hX
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hω0 : (0 : ℝ) ≤ h.primeFactors.card := Nat.cast_nonneg _
  have hLogh := Real.log_le_log hh hhScale
  rw [Real.log_sqrt (by positivity : 0 ≤ 2 * X),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne'] at hLogh
  have hω := paperArc_primeFactors_log_bound (by omega : 0 < h)
  have hLog2low : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLog2up : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hOmega : (h.primeFactors.card : ℝ) ≤ (4 / 5 : ℝ) * Real.log X := by
    nlinarith [mul_le_mul_of_nonneg_left hLog2low hω0]
  have hLog3 : Real.log (3 * X) ≤ (5 / 4 : ℝ) * Real.log X := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hX0.ne']
    linarith [Real.log_three_lt_d9]
  have hBound := mul_le_mul hOmega hLog3
    (Real.log_nonneg (by nlinarith : 1 ≤ 3 * X)) (by nlinarith : 0 ≤ (4 / 5 : ℝ) * Real.log X)
  nlinarith

theorem paperLatticeArc_denominator_scale {X D : ℝ}
    (hD : 1 ≤ D) (h : ℕ) (hScale : (h : ℝ) * D ≤ Real.sqrt (2 * X)) :
    (h : ℝ) ≤ Real.sqrt (2 * X) :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) hD).trans hScale

theorem paperLatticeArc_mellinLogBudget_le {X D : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (hD : 1 ≤ D)
    {q h : ℕ} [NeZero q] (hqh : q ≤ h)
    (hScale : (h : ℝ) * D ≤ Real.sqrt (2 * X)) :
    mellinLogBudget q (7 * D) ≤ (5 / 6 : ℝ) * Real.log X := by
  unfold mellinLogBudget
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqD : (q : ℝ) * D ≤ 3 * Real.sqrt X :=
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqh) (by linarith : 0 ≤ D)).trans hScale).trans
      (paperLatticeArc_sqrt_two_scale (by linarith : 0 ≤ X))
  exact paperArc_logbudget_le (by linarith) hq hD hqD

theorem paperLatticeArc_inductionCost_le_scaled {X D : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (hD : 1 ≤ D)
    {h : ℕ} (hh0 : 1 ≤ h) (hScale : (h : ℝ) * D ≤ Real.sqrt (2 * X)) :
    ((h.primeFactors.card : ℝ) * Real.log (3 * X)) * (Real.sqrt (Nat.totient h) + 1) ≤
      (2 * Real.log X / Real.sqrt X) * (Real.sqrt ((h : ℝ) * X * D) * Real.log X) := by
  have hX0 : 0 < X := by linarith
  have hS : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hRootD : (1 : ℝ) ≤ Real.sqrt D := by
    apply (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ D)).mpr
    simpa using hD
  calc
    _ ≤ Real.log X ^ 2 * (2 * Real.sqrt (h : ℝ)) :=
      mul_le_mul (paperLatticeArc_induction_cost_le_log_sq hX hh0 (paperLatticeArc_denominator_scale hD h hScale))
        (paperArc_sqrt_totient_add_one_le hh0) (by positivity) (sq_nonneg _)
    _ ≤ (Real.log X ^ 2 * (2 * Real.sqrt (h : ℝ))) * Real.sqrt D :=
      le_mul_of_one_le_right (by positivity) hRootD
    _ = _ := by
      rw [paperArc_sqrt_product hX0.le h]
      field_simp

theorem paperLatticeArc_inductionCost_normalized_le {X D : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (hD : 1 ≤ D)
    {h : ℕ} (hh0 : 1 ≤ h) (hScale : (h : ℝ) * D ≤ Real.sqrt (2 * X)) :
    (((h.primeFactors.card : ℝ) * Real.log (3 * X)) * (Real.sqrt (Nat.totient h) + 1)) /
      (Real.sqrt ((h : ℝ) * X * D) * Real.log X) ≤ 2 * Real.log X / Real.sqrt X := by
  have hX0 : 0 < X := by linarith
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hL : 0 < Real.log X := by linarith [paperLatticeArc_log_lower hX]
  apply (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by positivity : 0 < (h : ℝ) * X * D)) hL)).mpr
  exact paperLatticeArc_inductionCost_le_scaled hX hD hh0 hScale

theorem paperLatticeArc_primitiveCoefficient_budget {X D : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (hD : 1 ≤ D)
    {q h : ℕ} [NeZero q] (hqh : q ≤ h)
    (hScale : (h : ℝ) * D ≤ Real.sqrt (2 * X)) :
    Real.sqrt (Nat.totient h) *
      ((44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * D) * mellinLogBudget q (7 * D)) ≤
      ((44 + 32 * X ^ (-1 / 4 : ℝ)) * (5 / 6 : ℝ)) *
        (Real.sqrt ((h : ℝ) * X * D) * Real.log X) := by
  have hX0 : 0 < X := by linarith
  have hB0 : 0 ≤ mellinLogBudget q (7 * D) := by
    linarith [mellinLogBudget_ge_ten (q := q) (by positivity : 0 < 7 * D)]
  have hPhi : Real.sqrt (Nat.totient h) ≤ Real.sqrt (h : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.totient_le h))
  have hMultiply := mul_le_mul hPhi (paperLatticeArc_mellinLogBudget_le hX hD hqh hScale)
    hB0 (Real.sqrt_nonneg _)
  calc
    _ = ((44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * D)) *
        (Real.sqrt (Nat.totient h) * mellinLogBudget q (7 * D)) := by ring
    _ ≤ ((44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * D)) *
        (Real.sqrt (h : ℝ) * ((5 / 6 : ℝ) * Real.log X)) :=
      mul_le_mul_of_nonneg_left hMultiply (by positivity)
    _ = _ := by
      rw [paperArc_sqrt_product hX0.le h, Real.sqrt_mul hX0.le]
      ring

theorem paperLatticeArc_total_scalar_budget_lt_thirtySeven {X D : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (hD : 1 ≤ D)
    {q h : ℕ} [NeZero q] (hh0 : 1 ≤ h) (hqh : q ≤ h)
    (hScale : (h : ℝ) * D ≤ Real.sqrt (2 * X)) :
    Real.sqrt (Nat.totient h) *
      ((44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * D) * mellinLogBudget q (7 * D)) +
      ((h.primeFactors.card : ℝ) * Real.log (3 * X)) * (Real.sqrt (Nat.totient h) + 1) <
      37 * Real.sqrt ((h : ℝ) * X * D) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hL : 0 < Real.log X := by linarith [paperLatticeArc_log_lower hX]
  have hPositive : 0 < Real.sqrt ((h : ℝ) * X * D) * Real.log X :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hL
  calc
    _ ≤ (((44 + 32 * X ^ (-1 / 4 : ℝ)) * (5 / 6 : ℝ)) *
        (Real.sqrt ((h : ℝ) * X * D) * Real.log X)) +
        ((2 * Real.log X / Real.sqrt X) * (Real.sqrt ((h : ℝ) * X * D) * Real.log X)) :=
      add_le_add (paperLatticeArc_primitiveCoefficient_budget hX hD hqh hScale)
        (paperLatticeArc_inductionCost_le_scaled hX hD hh0 hScale)
    _ = ((44 + 32 * X ^ (-1 / 4 : ℝ)) * (5 / 6 : ℝ) + 2 * Real.log X / Real.sqrt X) *
        (Real.sqrt ((h : ℝ) * X * D) * Real.log X) := by ring
    _ < 37 * (Real.sqrt ((h : ℝ) * X * D) * Real.log X) :=
      mul_lt_mul_of_pos_right (paperArc_coefficient_lt_thirtySeven (by linarith)) hPositive
    _ = _ := by ring

theorem paperLatticeArc_total_scalar_budget_for_beta {X beta : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) {q h : ℕ} [NeZero q]
    (hh0 : 1 ≤ h) (hqh : q ≤ h)
    (hScale : (h : ℝ) * (1 + X * |beta|) ≤ Real.sqrt (2 * X)) :
    Real.sqrt (Nat.totient h) *
      ((44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|)) *
        mellinLogBudget q (7 * (1 + X * |beta|))) +
      ((h.primeFactors.card : ℝ) * Real.log (3 * X)) * (Real.sqrt (Nat.totient h) + 1) <
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X := by
  have hX0 : 0 < X := by linarith
  exact paperLatticeArc_total_scalar_budget_lt_thirtySeven hX
    (le_add_of_nonneg_right (mul_nonneg hX0.le (abs_nonneg _))) hh0 hqh hScale

end GoldbachAudit.PaperA
