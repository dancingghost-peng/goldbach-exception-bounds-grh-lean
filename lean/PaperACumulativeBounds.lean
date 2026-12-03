import PaperACumulativeBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The actual cumulative bound from the dyadic theorem and the explicitly stated finite verification. -/

noncomputable section

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem cumulative_dyadic_sqrt_factor {Y : ℝ} (hY : 0 ≤ Y) :
    ((1 + Real.sqrt 2) + 1) * Real.sqrt (Y / 2) =
      (1 + Real.sqrt 2) * Real.sqrt Y := by
  have hRoot : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hIdentity : ((1 + Real.sqrt 2) + 1) = (1 + Real.sqrt 2) * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hIdentity, Real.sqrt_div hY]
  field_simp

theorem cumulativeCountFromDyadicBounds (C : ℝ) (hC : 0 ≤ C)
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18))
    (hDyadic : ∀ X : ℝ, 2 * 10 ^ 18 ≤ X →
      ((dyadicExceptions X).card : ℝ) ≤ C * Real.sqrt X * Real.log X ^ 3)
    {Y : ℝ} (hY : 1 ≤ Y) :
    ((cumulativeExceptions Y).card : ℝ) ≤
      (1 + Real.sqrt 2) * C * Real.sqrt Y * Real.log Y ^ 3 := by
  suffices hAll : ∀ n : ℕ, ∀ Z : ℝ, 1 ≤ Z → ⌊Z⌋₊ = n →
      ((cumulativeExceptions Z).card : ℝ) ≤
        (1 + Real.sqrt 2) * C * Real.sqrt Z * Real.log Z ^ 3 from hAll ⌊Y⌋₊ Y hY rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Z hZ hFloor
    by_cases hSmall : Z ≤ 4 * 10 ^ 18
    · rw [cumulativeExceptions_eq_empty_of_verification (by linarith : 0 ≤ Z) hSmall hVerification]
      simp only [Finset.card_empty, Nat.cast_zero]
      have hLog : 0 ≤ Real.log Z := Real.log_nonneg hZ
      positivity
    · have hLarge : 4 * 10 ^ 18 < Z := lt_of_not_ge hSmall
      have hHalf : 1 ≤ Z / 2 := by linarith
      have hFloorHalf : ⌊Z / 2⌋₊ < n := by
        apply (Nat.floor_lt (by linarith : 0 ≤ Z / 2)).mpr
        have hFloorLow := Nat.lt_floor_add_one Z
        rw [hFloor] at hFloorLow
        linarith
      have hRecursion := ih ⌊Z / 2⌋₊ hFloorHalf (Z / 2) hHalf rfl
      have hWindow := hDyadic (Z / 2) (by linarith)
      have hLogHalf : 0 ≤ Real.log (Z / 2) := Real.log_nonneg hHalf
      have hLog : Real.log (Z / 2) ≤ Real.log Z :=
        Real.log_le_log (by linarith) (by linarith)
      have hLogCube : Real.log (Z / 2) ^ 3 ≤ Real.log Z ^ 3 :=
        pow_le_pow_left₀ hLogHalf hLog 3
      rw [cumulativeExceptions_card_split (by linarith : (8 : ℝ) ≤ Z), Nat.cast_add]
      calc
        _ ≤ (1 + Real.sqrt 2) * C * Real.sqrt (Z / 2) * Real.log (Z / 2) ^ 3 +
            C * Real.sqrt (Z / 2) * Real.log (Z / 2) ^ 3 := add_le_add hRecursion hWindow
        _ = (((1 + Real.sqrt 2) + 1) * Real.sqrt (Z / 2)) * C * Real.log (Z / 2) ^ 3 := by ring
        _ ≤ (((1 + Real.sqrt 2) + 1) * Real.sqrt (Z / 2)) * C * Real.log Z ^ 3 :=
          mul_le_mul_of_nonneg_left hLogCube (by positivity)
        _ = _ := by rw [cumulative_dyadic_sqrt_factor (by linarith : 0 ≤ Z)]; ring

theorem cumulativeCountFromDyadicFloors
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18))
    (hDyadic : ∀ X : ℝ, 2 * 10 ^ 18 ≤ X →
      ((dyadicExceptions X).card : ℤ) ≤
        ⌊(841387550000000000 / 183437884010817 : ℝ) *
          (Real.sqrt X * Real.log X ^ 3)⌋)
    {Y : ℝ} (hY : 1 ≤ Y) :
    ((cumulativeExceptions Y).card : ℤ) ≤
      ⌊(1 + Real.sqrt 2) * (841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt Y * Real.log Y ^ 3)⌋ := by
  apply Int.le_floor.mpr
  have hDyadicReal (X : ℝ) (hX : 2 * 10 ^ 18 ≤ X) :
      ((dyadicExceptions X).card : ℝ) ≤
        (841387550000000000 / 183437884010817 : ℝ) * Real.sqrt X * Real.log X ^ 3 := by
    have hCast : ((dyadicExceptions X).card : ℝ) ≤
        (⌊(841387550000000000 / 183437884010817 : ℝ) *
          (Real.sqrt X * Real.log X ^ 3)⌋ : ℤ) := by exact_mod_cast hDyadic X hX
    exact hCast.trans (by simpa only [mul_assoc] using
      (Int.floor_le ((841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3))))
  have h := cumulativeCountFromDyadicBounds
    (841387550000000000 / 183437884010817 : ℝ) (by norm_num) hVerification hDyadicReal hY
  simpa only [Int.cast_natCast, mul_assoc] using h

theorem cumulativeCountFromBoundedDyadicBounds (C : ℝ) (hC : 0 ≤ C)
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18))
    {Y : ℝ} (hY : 1 ≤ Y)
    (hDyadic : ∀ X : ℝ, 2 * 10 ^ 18 ≤ X → 2 * X ≤ Y →
      ((dyadicExceptions X).card : ℝ) ≤ C * Real.sqrt X * Real.log X ^ 3) :
    ((cumulativeExceptions Y).card : ℝ) ≤
      (1 + Real.sqrt 2) * C * Real.sqrt Y * Real.log Y ^ 3 := by
  suffices hAll : ∀ n : ℕ, ∀ Z : ℝ, 1 ≤ Z → Z ≤ Y → ⌊Z⌋₊ = n →
      ((cumulativeExceptions Z).card : ℝ) ≤
        (1 + Real.sqrt 2) * C * Real.sqrt Z * Real.log Z ^ 3 from hAll ⌊Y⌋₊ Y hY le_rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Z hZ hZY hFloor
    by_cases hSmall : Z ≤ 4 * 10 ^ 18
    · rw [cumulativeExceptions_eq_empty_of_verification (by linarith : 0 ≤ Z) hSmall hVerification]
      simp only [Finset.card_empty, Nat.cast_zero]
      have hLog : 0 ≤ Real.log Z := Real.log_nonneg hZ
      positivity
    · have hLarge : 4 * 10 ^ 18 < Z := lt_of_not_ge hSmall
      have hHalf : 1 ≤ Z / 2 := by linarith
      have hFloorHalf : ⌊Z / 2⌋₊ < n := by
        apply (Nat.floor_lt (by linarith : 0 ≤ Z / 2)).mpr
        have hFloorLow := Nat.lt_floor_add_one Z
        rw [hFloor] at hFloorLow
        linarith
      have hRecursion := ih ⌊Z / 2⌋₊ hFloorHalf (Z / 2) hHalf (by linarith) rfl
      have hWindow := hDyadic (Z / 2) (by linarith) (by linarith)
      have hLogHalf : 0 ≤ Real.log (Z / 2) := Real.log_nonneg hHalf
      have hLog : Real.log (Z / 2) ≤ Real.log Z :=
        Real.log_le_log (by linarith) (by linarith)
      have hLogCube : Real.log (Z / 2) ^ 3 ≤ Real.log Z ^ 3 :=
        pow_le_pow_left₀ hLogHalf hLog 3
      rw [cumulativeExceptions_card_split (by linarith : (8 : ℝ) ≤ Z), Nat.cast_add]
      calc
        _ ≤ (1 + Real.sqrt 2) * C * Real.sqrt (Z / 2) * Real.log (Z / 2) ^ 3 +
            C * Real.sqrt (Z / 2) * Real.log (Z / 2) ^ 3 := add_le_add hRecursion hWindow
        _ = (((1 + Real.sqrt 2) + 1) * Real.sqrt (Z / 2)) * C * Real.log (Z / 2) ^ 3 := by ring
        _ ≤ (((1 + Real.sqrt 2) + 1) * Real.sqrt (Z / 2)) * C * Real.log Z ^ 3 :=
          mul_le_mul_of_nonneg_left hLogCube (by positivity)
        _ = _ := by rw [cumulative_dyadic_sqrt_factor (by linarith : 0 ≤ Z)]; ring

theorem cumulativeCountFromBoundedDyadicFloors
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18))
    {Y : ℝ} (hY : 1 ≤ Y)
    (hDyadic : ∀ X : ℝ, 2 * 10 ^ 18 ≤ X → 2 * X ≤ Y →
      ((dyadicExceptions X).card : ℤ) ≤
        ⌊(841387550000000000 / 183437884010817 : ℝ) *
          (Real.sqrt X * Real.log X ^ 3)⌋) :
    ((cumulativeExceptions Y).card : ℤ) ≤
      ⌊(1 + Real.sqrt 2) * (841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt Y * Real.log Y ^ 3)⌋ := by
  apply Int.le_floor.mpr
  have hDyadicReal (X : ℝ) (hX : 2 * 10 ^ 18 ≤ X) (hXY : 2 * X ≤ Y) :
      ((dyadicExceptions X).card : ℝ) ≤
        (841387550000000000 / 183437884010817 : ℝ) * Real.sqrt X * Real.log X ^ 3 := by
    have hCast : ((dyadicExceptions X).card : ℝ) ≤
        (⌊(841387550000000000 / 183437884010817 : ℝ) *
          (Real.sqrt X * Real.log X ^ 3)⌋ : ℤ) := by exact_mod_cast hDyadic X hX hXY
    exact hCast.trans (by simpa only [mul_assoc] using
      (Int.floor_le ((841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3))))
  have h := cumulativeCountFromBoundedDyadicBounds
    (841387550000000000 / 183437884010817 : ℝ) (by norm_num) hVerification hY hDyadicReal
  simpa only [Int.cast_natCast, mul_assoc] using h

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.cumulativeCountFromDyadicBounds
#print axioms GoldbachAudit.PaperA.cumulativeCountFromDyadicBounds
#check GoldbachAudit.PaperA.cumulativeCountFromDyadicFloors
#print axioms GoldbachAudit.PaperA.cumulativeCountFromDyadicFloors
#check GoldbachAudit.PaperA.cumulativeCountFromBoundedDyadicFloors
#print axioms GoldbachAudit.PaperA.cumulativeCountFromBoundedDyadicFloors
