import PaperACumulativeSharp
import PaperAFullLocal

/-! The manuscript's sharp finite dyadic sum under global or conductor-local GRH. -/

noncomputable section

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem cumulativeSharpUnderLocalGRH {Y : ℝ} (hY : (4 * 10 ^ 18 : ℝ) ≤ Y)
    (grh : PrimitiveDirichletGRHUpTo (⌊Real.sqrt Y⌋₊ : ℝ))
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18)) :
    ∃ J : ℕ, 2 * 10 ^ 18 ≤ paperDyadicScale Y J ∧
      paperDyadicScale Y J < 4 * 10 ^ 18 ∧
      ((cumulativeExceptions Y).card : ℤ) ≤
        ∑ j ∈ Finset.range (J + 1), paperCumulativeSharpTerm (paperDyadicScale Y j) := by
  apply cumulativeSharpFromBoundedWindows hVerification hY
  intro X hX hXY
  have grhX : PrimitiveDirichletGRHUpTo (⌊Real.sqrt (2 * X)⌋₊ : ℝ) :=
    PrimitiveDirichletGRHUpTo.mono grh
      (Nat.cast_le.mpr (Nat.floor_mono (Real.sqrt_le_sqrt hXY)))
  exact dyadicOverlapCountUnderLocalGRH hX grhX hVerification

theorem cumulativeSharpUnderGRH {Y : ℝ} (hY : (4 * 10 ^ 18 : ℝ) ≤ Y)
    (grh : PrimitiveDirichletGRH)
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18)) :
    ∃ J : ℕ, 2 * 10 ^ 18 ≤ paperDyadicScale Y J ∧
      paperDyadicScale Y J < 4 * 10 ^ 18 ∧
      ((cumulativeExceptions Y).card : ℤ) ≤
        ∑ j ∈ Finset.range (J + 1), paperCumulativeSharpTerm (paperDyadicScale Y j) := by
  apply cumulativeSharpFromBoundedWindows hVerification hY
  intro X hX _
  exact dyadicOverlapCountUnderGRH hX grh hVerification

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.cumulativeSharpUnderLocalGRH
#print axioms GoldbachAudit.PaperA.cumulativeSharpUnderLocalGRH
#check GoldbachAudit.PaperA.cumulativeSharpUnderGRH
#print axioms GoldbachAudit.PaperA.cumulativeSharpUnderGRH
