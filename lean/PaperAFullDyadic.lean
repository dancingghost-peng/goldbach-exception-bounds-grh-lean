import PaperAActualArcBounds
import PaperAActualArcEndpoint
import PaperACumulativeBounds

/-! The actual paper endpoints: no circle-method or analytic-estimate
parameters remain. GRH is retained as the stated mathematical hypothesis. -/

noncomputable section
set_option autoImplicit false
namespace GoldbachAudit.PaperA

theorem dyadicCountUnderGRH_proved {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRH) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ :=
  dyadicCountForActualModel_two_inputs hX grh
    (paperMajorArc_bound_under_grh hX grh) (paperMinorArc_bound_under_grh hX grh)

theorem cumulativeCountUnderGRH_proved
    (grh : PrimitiveDirichletGRH)
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18))
    {Y : ℝ} (hY : 1 ≤ Y) :
    ((cumulativeExceptions Y).card : ℤ) ≤
      ⌊(1 + Real.sqrt 2) * (841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt Y * Real.log Y ^ 3)⌋ :=
  cumulativeCountFromDyadicFloors hVerification (fun _ hX => dyadicCountUnderGRH_proved hX grh) hY

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.dyadicCountUnderGRH_proved
#print axioms GoldbachAudit.PaperA.dyadicCountUnderGRH_proved
#check GoldbachAudit.PaperA.cumulativeCountUnderGRH_proved
#print axioms GoldbachAudit.PaperA.cumulativeCountUnderGRH_proved
