import PaperACumulativeBounds
import PaperAOverlapBounds

/-! Actual finite dyadic sums retaining the integer floors and verification overlap. -/

noncomputable section

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperDyadicScale (Y : ℝ) (j : ℕ) : ℝ := Y / (2 : ℝ) ^ (j + 1)

def paperCumulativeSharpTerm (X : ℝ) : ℤ :=
  min ⌊(841387550000000000 / 183437884010817 : ℝ) *
    (Real.sqrt X * Real.log X ^ 3)⌋
    ((⌊X⌋₊ - max ⌊X / 2⌋₊ (2 * 10 ^ 18) : ℕ) : ℤ)

theorem paperDyadicScale_zero (Y : ℝ) : paperDyadicScale Y 0 = Y / 2 := by
  simp only [paperDyadicScale, Nat.zero_add, pow_one]

theorem paperDyadicScale_half (Y : ℝ) (j : ℕ) :
    paperDyadicScale (Y / 2) j = paperDyadicScale Y (j + 1) := by
  unfold paperDyadicScale
  rw [pow_succ (2 : ℝ) (j + 1)]
  ring

theorem paperCumulativeSharp_sum_step (Y : ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1 + 1), paperCumulativeSharpTerm (paperDyadicScale Y j)) =
      (∑ j ∈ Finset.range (J + 1), paperCumulativeSharpTerm (paperDyadicScale (Y / 2) j)) +
        paperCumulativeSharpTerm (Y / 2) := by
  rw [Finset.sum_range_succ', paperDyadicScale_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [paperDyadicScale_half]

theorem cumulativeSharpFromBoundedWindows
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18))
    {Y : ℝ} (hY : 4 * 10 ^ 18 ≤ Y)
    (hWindow : ∀ X : ℝ, 2 * 10 ^ 18 ≤ X → 2 * X ≤ Y →
      ((dyadicExceptions X).card : ℤ) ≤ paperCumulativeSharpTerm X) :
    ∃ J : ℕ, 2 * 10 ^ 18 ≤ paperDyadicScale Y J ∧
      paperDyadicScale Y J < 4 * 10 ^ 18 ∧
      ((cumulativeExceptions Y).card : ℤ) ≤
        ∑ j ∈ Finset.range (J + 1), paperCumulativeSharpTerm (paperDyadicScale Y j) := by
  suffices hAll : ∀ n : ℕ, ∀ Z : ℝ, 4 * 10 ^ 18 ≤ Z → Z ≤ Y → ⌊Z⌋₊ = n →
      ∃ J : ℕ, 2 * 10 ^ 18 ≤ paperDyadicScale Z J ∧
        paperDyadicScale Z J < 4 * 10 ^ 18 ∧
        ((cumulativeExceptions Z).card : ℤ) ≤
          ∑ j ∈ Finset.range (J + 1), paperCumulativeSharpTerm (paperDyadicScale Z j)
    from hAll ⌊Y⌋₊ Y hY le_rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Z hZ hZY hFloor
    by_cases hTerminal : Z < 8 * 10 ^ 18
    · refine ⟨0, ?_, ?_, ?_⟩
      · rw [paperDyadicScale_zero]
        linarith
      · rw [paperDyadicScale_zero]
        linarith
      · have hEmpty : cumulativeExceptions (Z / 2) = ∅ :=
          cumulativeExceptions_eq_empty_of_verification (by linarith) (by linarith) hVerification
        have hSplit : ((cumulativeExceptions Z).card : ℤ) = ((dyadicExceptions (Z / 2)).card : ℤ) := by
          rw [cumulativeExceptions_card_split (by linarith : (8 : ℝ) ≤ Z), hEmpty]
          simp
        rw [hSplit]
        simpa only [Nat.zero_add, Finset.sum_range_one, paperDyadicScale_zero] using
          hWindow (Z / 2) (by linarith) (by linarith)
    · have hHigh : 8 * 10 ^ 18 ≤ Z := le_of_not_gt hTerminal
      have hFloorHalf : ⌊Z / 2⌋₊ < n := by
        apply (Nat.floor_lt (by linarith : 0 ≤ Z / 2)).mpr
        have hFloorLow := Nat.lt_floor_add_one Z
        rw [hFloor] at hFloorLow
        linarith
      obtain ⟨J, hLastLow, hLastHigh, hCount⟩ :=
        ih ⌊Z / 2⌋₊ hFloorHalf (Z / 2) (by linarith) (by linarith) rfl
      refine ⟨J + 1, ?_, ?_, ?_⟩
      · rw [← paperDyadicScale_half]
        exact hLastLow
      · rw [← paperDyadicScale_half]
        exact hLastHigh
      · rw [cumulativeExceptions_card_split (by linarith : (8 : ℝ) ≤ Z), Nat.cast_add]
        have hCurrent := hWindow (Z / 2) (by linarith) (by linarith)
        exact (add_le_add hCount hCurrent).trans_eq (paperCumulativeSharp_sum_step Z J).symm

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.cumulativeSharpFromBoundedWindows
#print axioms GoldbachAudit.PaperA.cumulativeSharpFromBoundedWindows
