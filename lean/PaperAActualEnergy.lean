import PaperAMangoldtEnergy
import PaperASquaredWeightFormula
import PaperAModelBudgets
import GoldbachAudit.PaperACompletedL

/-!
The actual GRH implication for Paper A's S-energy. The squared-weight
explicit formula is constructed in PaperASquaredWeightFormula, while
PaperAMangoldtEnergy connects it to the actual finite exponential sum.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperSquaredMangoldtMass_error_under_grh {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) :
    |paperSquaredMangoldtMass X - 13 * X / 6| ≤
      240 * Real.sqrt X + 3000 * X ^ (1 / 4 : ℝ) := by
  have hX0 : 0 < X := by linarith
  have h := norm_squaredWeight_error_le hX grh
  rw [← paperSquaredMangoldtMass_eq_tsum hX0] at h
  have hMain : (13 / 6 : ℂ) * X = ((13 * X / 6 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hMain, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- The original 89/40 S-energy input follows from the actual GRH statement alone. -/
theorem paperMangoldtSum_energy_budget_under_grh {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (grh : PrimitiveDirichletGRH) :
    (∫ x : AddCircle (1 : ℝ), ‖mangoldtSum X x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (89 / 40 : ℝ) * (X * Real.log X) := by
  exact paperMangoldtSum_energy_budget_of_explicit_error hX
    (paperSquaredMangoldtMass_error_under_grh (by linarith) grh)

/-- Only the series lower bound and the two pointwise arc estimates remain. -/
theorem dyadicCountForActualModel_three_inputs {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (grh : PrimitiveDirichletGRH)
    (hSeries : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      (13 / 10 : ℝ) ≤ paperSingularSeries X n)
    (hMajor : ∀ t ∈ paperMajorArcs X,
      ‖mangoldtSum X t - paperMajorModel X t‖ ^ 2 ≤
        15 * (X * Real.sqrt X * Real.log X ^ 2))
    (hMinor : ∀ t ∉ paperMajorArcs X,
      ‖mangoldtSum X t‖ ^ 2 ≤ 1945 * (X * Real.sqrt X * Real.log X ^ 2)) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ := by
  exact dyadicCountForActualModel_four_inputs hX hSeries hMajor hMinor
    (paperMangoldtSum_energy_budget_under_grh hX grh)

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperMangoldtSum_energy_budget_under_grh
#print axioms GoldbachAudit.PaperA.paperMangoldtSum_energy_budget_under_grh
#check GoldbachAudit.PaperA.dyadicCountForActualModel_three_inputs
#print axioms GoldbachAudit.PaperA.dyadicCountForActualModel_three_inputs
