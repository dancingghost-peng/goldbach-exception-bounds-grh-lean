import PaperAActualEnergy
import PaperASingularLower

/-!
The actual counting endpoint after proving the series, model tail and both
energy inputs. Only the major- and minor-arc pointwise estimates remain.
-/

noncomputable section

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem dyadicCountForActualModel_two_inputs {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (grh : PrimitiveDirichletGRH)
    (hMajor : ∀ t ∈ paperMajorArcs X,
      ‖mangoldtSum X t - paperMajorModel X t‖ ^ 2 ≤
        15 * (X * Real.sqrt X * Real.log X ^ 2))
    (hMinor : ∀ t ∉ paperMajorArcs X,
      ‖mangoldtSum X t‖ ^ 2 ≤ 1945 * (X * Real.sqrt X * Real.log X ^ 2)) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ := by
  exact dyadicCountForActualModel_three_inputs hX grh
    (paperSingularSeries_actual_dyadic_lower hX) hMajor hMinor

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.dyadicCountForActualModel_two_inputs
#print axioms GoldbachAudit.PaperA.dyadicCountForActualModel_two_inputs
