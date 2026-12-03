import PaperARamanujanReality

/-! Actual model tail, reduced to an explicit finite reciprocal-totient sum. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

/-- All circle geometry, Fourier phases and real-series identifications are discharged. -/
theorem paperMajorModel_tail_le_sum {X : ℝ} (hX : 4 ≤ X) (N : ℕ) :
    ‖fourierCoeff (fun x => paperMajorModel X x ^ 2) (N : ℤ) -
        ((paperMainTerm X (N : ℝ) * paperSingularSeries X N : ℝ) : ℂ)‖ ≤
      (25 * 100 ^ 3 * (⌊Real.sqrt X⌋₊ : ℝ) ^ 3 /
        (6 * Real.pi ^ 4 * X ^ 2)) *
        ∑ h ∈ paperMajorDenominators X, (h : ℝ) ^ 3 / (Nat.totient h : ℝ) := by
  have hX0 : 0 < X := by linarith
  let main : ℂ := (paperMainTerm X (N : ℝ) : ℂ)
  let localIntegral : ℕ → ℂ := fun h =>
    ∫ beta in (-(paperArcRadius X h))..(paperArcRadius X h),
      paperContinuousTerm X beta ^ 2 * paperPhase (-(N : ℝ)) beta
  let cost : ℕ → ℝ := fun h =>
    25 * (100 * (h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ)) ^ 3 / (6 * Real.pi ^ 4 * X ^ 2)
  have hCost0 (h : ℕ) : 0 ≤ cost h := by dsimp [cost]; positivity
  have hLocal (h : ℕ) (hh : h ∈ paperMajorDenominators X) :
      ‖localIntegral h - main‖ ≤ cost h :=
    paperContinuousTerm_original_arc_error hX (paperMajorDenominator_pos hh) (N : ℝ)
  have hMain : ((paperMainTerm X (N : ℝ) * paperSingularSeries X N : ℝ) : ℂ) =
      ∑ h ∈ paperMajorDenominators X, ∑ a ∈ paperMajorNumerators h,
        paperArcCoefficient h ^ 2 * paperPhase (-(N : ℝ) / h) a * main := by
    rw [Complex.ofReal_mul, ← paperSingularSeries_complex_eq]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro a ha
    dsimp [main]
    ring
  have hDiff : fourierCoeff (fun x => paperMajorModel X x ^ 2) (N : ℤ) -
      ((paperMainTerm X (N : ℝ) * paperSingularSeries X N : ℝ) : ℂ) =
      ∑ h ∈ paperMajorDenominators X, ∑ a ∈ paperMajorNumerators h,
        paperArcCoefficient h ^ 2 * paperPhase (-(N : ℝ) / h) a *
          (localIntegral h - main) := by
    rw [paperMajorModel_square_fourier_eq_sum hX, hMain]
    simp only [Int.cast_natCast, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro a ha
    dsimp [localIntegral]
    ring
  rw [hDiff]
  calc
    _ ≤ ∑ h ∈ paperMajorDenominators X, ∑ a ∈ paperMajorNumerators h,
        ‖paperArcCoefficient h ^ 2 * paperPhase (-(N : ℝ) / h) a *
          (localIntegral h - main)‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro h hh
      exact norm_sum_le _ _
    _ ≤ ∑ h ∈ paperMajorDenominators X, ∑ _a ∈ paperMajorNumerators h,
        ‖paperArcCoefficient h‖ ^ 2 * cost h := by
      apply Finset.sum_le_sum
      intro h hh
      apply Finset.sum_le_sum
      intro a ha
      simp only [norm_mul, norm_pow, paperPhase_norm, mul_one]
      exact mul_le_mul_of_nonneg_left (hLocal h hh) (sq_nonneg _)
    _ = ∑ h ∈ paperMajorDenominators X,
        ((Nat.totient h : ℝ) * ‖paperArcCoefficient h‖ ^ 2) * cost h := by
      simp only [Finset.sum_const, nsmul_eq_mul, paperMajorNumerators_card]
      apply Finset.sum_congr rfl
      intro h hh
      ring
    _ ≤ ∑ h ∈ paperMajorDenominators X, (1 / (Nat.totient h : ℝ)) * cost h := by
      exact Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_right
        (paperArcCoefficient_totient_bound (paperMajorDenominator_pos hh)) (hCost0 h))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      dsimp [cost]
      ring

theorem paperDenominatorCutoff_cube_le {X : ℝ} (hX : 0 ≤ X) :
    (⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) ^ 3 ≤ X := by
  calc
    _ ≤ (X ^ (1 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 3
    _ = X := by
      rw [← Real.rpow_mul_natCast hX]
      norm_num

/-- The actual floor cutoffs fit the original tail budget at every scale. -/
theorem paperMajorModel_tail_scalar_budget {X : ℝ} (hX : 4 ≤ X) :
    (25 * 100 ^ 3 * (⌊Real.sqrt X⌋₊ : ℝ) ^ 3 /
      (6 * Real.pi ^ 4 * X ^ 2)) *
      (Real.exp 1 * (⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) ^ 3) ≤ arcTailCost X := by
  have hX0 : 0 < X := by linarith
  have hH := paperDenominatorCutoff_cube_le hX0.le
  have hQ : (⌊Real.sqrt X⌋₊ : ℝ) ^ 3 ≤ Real.sqrt X ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg X)) 3
  have hprod : (⌊Real.sqrt X⌋₊ : ℝ) ^ 3 * (⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) ^ 3 ≤
      X ^ 2 * Real.sqrt X := by
    calc
      _ ≤ Real.sqrt X ^ 3 * X := mul_le_mul hQ hH (by positivity) (by positivity)
      _ = X ^ 2 * Real.sqrt X := by
        have hsq := Real.sq_sqrt hX0.le
        rw [show Real.sqrt X ^ 3 = Real.sqrt X ^ 2 * Real.sqrt X by ring, hsq]
        ring
  let K : ℝ := 25 * Real.exp 1 * 100 ^ 3 / (6 * Real.pi ^ 4)
  calc
    _ = K * (((⌊Real.sqrt X⌋₊ : ℝ) ^ 3 * (⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) ^ 3) / X ^ 2) := by
      dsimp [K]
      ring
    _ ≤ K * Real.sqrt X := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (sq_pos_of_pos hX0)).mpr (by nlinarith only [hprod])) (by dsimp [K]; positivity)
    _ = arcTailCost X := rfl

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperMajorModel_tail_le_sum
#print axioms GoldbachAudit.PaperA.paperMajorModel_tail_scalar_budget
