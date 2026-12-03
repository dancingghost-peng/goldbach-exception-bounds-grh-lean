import PaperAModelTail
import PaperATotientSum
import GoldbachAudit.PaperAActual

/-!
The actual model-energy and model-tail budgets of Paper A. Neither estimate
has an arc geometry, integral transport, or reciprocal-totient sum premise.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperMajorModel_square_integral_budget {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    (∫ x : AddCircle (1 : ℝ), ‖paperMajorModel X x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (211 / 100 : ℝ) * (X * Real.log X) := by
  have hX4 : 4 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  let H : ℕ := ⌊X ^ (1 / 3 : ℝ)⌋₊
  have hsum := paper_sum_reciprocal_totient_le_exp_one H
  change (∑ h ∈ paperMajorDenominators X, 1 / (Nat.totient h : ℝ)) ≤
    Real.exp 1 * (1 + Real.log (H : ℝ)) at hsum
  calc
    _ ≤ (13 * X / 6) * ∑ h ∈ paperMajorDenominators X, 1 / (Nat.totient h : ℝ) :=
      paperMajorModel_square_integral_le_sum hX4
    _ ≤ (13 * X / 6) * (Real.exp 1 * (1 + Real.log (H : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (13 * X / 6) * (Real.exp 1 * (1 + Real.log X / 3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hlog : 1 + Real.log (H : ℝ) ≤ 1 + Real.log X / 3 := by
        dsimp [H]
        linarith [paperDenominatorCutoff_log_le hX1]
      exact mul_le_mul_of_nonneg_left hlog (Real.exp_pos 1).le
    _ ≤ _ := paperMajorModel_energy_scalar_budget hX

theorem paperMajorModel_tail_budget {X : ℝ} (hX : 4 ≤ X) (N : ℕ) :
    ‖fourierCoeff (fun x => paperMajorModel X x ^ 2) (N : ℤ) -
        ((paperMainTerm X (N : ℝ) * paperSingularSeries X N : ℝ) : ℂ)‖ ≤ arcTailCost X := by
  let H : ℕ := ⌊X ^ (1 / 3 : ℝ)⌋₊
  have hsum := paper_sum_cube_div_totient_le_exp_one H
  change (∑ h ∈ paperMajorDenominators X, (h : ℝ) ^ 3 / (Nat.totient h : ℝ)) ≤
    Real.exp 1 * (H : ℝ) ^ 3 at hsum
  calc
    _ ≤ (25 * 100 ^ 3 * (⌊Real.sqrt X⌋₊ : ℝ) ^ 3 /
        (6 * Real.pi ^ 4 * X ^ 2)) *
        ∑ h ∈ paperMajorDenominators X, (h : ℝ) ^ 3 / (Nat.totient h : ℝ) :=
      paperMajorModel_tail_le_sum hX N
    _ ≤ (25 * 100 ^ 3 * (⌊Real.sqrt X⌋₊ : ℝ) ^ 3 /
        (6 * Real.pi ^ 4 * X ^ 2)) * (Real.exp 1 * (H : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ arcTailCost X := paperMajorModel_tail_scalar_budget hX

/-- Two former analytic inputs are now supplied by proofs for the actual model. -/
theorem dyadicCountForActualModel_four_inputs {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (hSeries : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      (13 / 10 : ℝ) ≤ paperSingularSeries X n)
    (hMajor : ∀ t ∈ paperMajorArcs X,
      ‖mangoldtSum X t - paperMajorModel X t‖ ^ 2 ≤
        15 * (X * Real.sqrt X * Real.log X ^ 2))
    (hMinor : ∀ t ∉ paperMajorArcs X,
      ‖mangoldtSum X t‖ ^ 2 ≤ 1945 * (X * Real.sqrt X * Real.log X ^ 2))
    (hSEnergy :
      (∫ t : AddCircle (1 : ℝ), ‖mangoldtSum X t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        (89 / 40 : ℝ) * (X * Real.log X)) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ := by
  apply dyadicCountForActualModel hX hSeries ?_ hMajor hMinor hSEnergy
    (paperMajorModel_square_integral_budget hX)
  intro n _ _ _
  exact paperMajorModel_tail_budget (by linarith) n

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperMajorModel_square_integral_budget
#print axioms GoldbachAudit.PaperA.paperMajorModel_tail_budget
#print axioms GoldbachAudit.PaperA.dyadicCountForActualModel_four_inputs
