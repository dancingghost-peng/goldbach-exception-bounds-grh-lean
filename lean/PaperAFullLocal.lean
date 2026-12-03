import PaperALocalArcBounds
import PaperAFullDyadic
import PaperAOverlapBounds

/-! The manuscript's fixed-scale conductor bounds, with all zero heights. -/

noncomputable section
set_option autoImplicit false
namespace GoldbachAudit.PaperA

theorem dyadicCountUnderLocalGRH {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRHUpTo (⌊Real.sqrt (2 * X)⌋₊ : ℝ)) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) * (Real.sqrt X * Real.log X ^ 3)⌋ :=
  dyadicCountForActualModel_four_inputs hX (paperSingularSeries_actual_dyadic_lower hX)
    (paperMajorArc_bound_under_conductor_bound hX grh)
    (paperMinorArc_bound_under_conductor_bound hX grh)
    (paperMangoldtSum_energy_budget_under_conductor_bound hX grh)

theorem dyadicOverlapCountUnderLocalGRH {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRHUpTo (⌊Real.sqrt (2 * X)⌋₊ : ℝ))
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18)) :
    ((dyadicExceptions X).card : ℤ) ≤
      min ⌊(841387550000000000 / 183437884010817 : ℝ) * (Real.sqrt X * Real.log X ^ 3)⌋
        ((⌊X⌋₊ - max ⌊X / 2⌋₊ (2 * 10 ^ 18) : ℕ) : ℤ) :=
  dyadicCountMinFromVerification hX hVerification (dyadicCountUnderLocalGRH hX grh)

theorem cumulativeCountUnderLocalGRH {Y : ℝ} (hY : (4 * 10 ^ 18 : ℝ) ≤ Y)
    (grh : PrimitiveDirichletGRHUpTo (⌊Real.sqrt Y⌋₊ : ℝ))
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18)) :
    ((cumulativeExceptions Y).card : ℤ) ≤
      ⌊(1 + Real.sqrt 2) * (841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt Y * Real.log Y ^ 3)⌋ := by
  apply cumulativeCountFromBoundedDyadicFloors hVerification (by linarith : 1 ≤ Y)
  intro X hX hXY
  apply dyadicCountUnderLocalGRH hX
  apply PrimitiveDirichletGRHUpTo.mono grh
  exact Nat.cast_le.mpr (Nat.floor_mono (Real.sqrt_le_sqrt hXY))

theorem dyadicOverlapCountUnderGRH {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRH)
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18)) :
    ((dyadicExceptions X).card : ℤ) ≤
      min ⌊(841387550000000000 / 183437884010817 : ℝ) * (Real.sqrt X * Real.log X ^ 3)⌋
        ((⌊X⌋₊ - max ⌊X / 2⌋₊ (2 * 10 ^ 18) : ℕ) : ℤ) :=
  dyadicCountMinFromVerification hX hVerification (dyadicCountUnderGRH_proved hX grh)

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.dyadicCountUnderLocalGRH
#print axioms GoldbachAudit.PaperA.dyadicCountUnderLocalGRH
#check GoldbachAudit.PaperA.cumulativeCountUnderLocalGRH
#print axioms GoldbachAudit.PaperA.cumulativeCountUnderLocalGRH
