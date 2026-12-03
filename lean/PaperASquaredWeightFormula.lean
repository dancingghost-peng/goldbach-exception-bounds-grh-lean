import PaperASquaredInfiniteContour
import PaperASquaredHorizontalDecay

/-! The actual squared-weight explicit formula and its numerical error.
All contours, zero sums and vertical integrals are constructed in the imported proofs.
The only number-theoretic hypothesis in the final theorem is PrimitiveDirichletGRH. -/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set Filter ArithmeticFunction
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation

namespace GoldbachAudit.PaperA

theorem squaredWeight_explicit_formula {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) :
    (∑' n : ℕ, (Λ n : ℂ) * paperSquaredWeight ((n : ℝ) / X)) =
      (13 / 6 : ℂ) * X -
        (∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p)) +
          squaredLeftRemainder X := by
  have hXpos : 0 < X := by linarith
  obtain ⟨T, hT, hLower, hAvoid, hEdges⟩ := exists_squaredHorizontalEdges_tendsto_zero grh
  have hPositive (n : ℕ) : 0 < T n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith [hLower n]
  have hTop := (hEdges X hX).1
  have hBottom := (hEdges X hX).2
  simp only [squaredHorizontalEdge, Complex.ofReal_neg] at hBottom hTop
  have hFormula := squaredContour_infinite_of_horizontal_tendsto hXpos grh hT hPositive hAvoid
    hBottom hTop
  rw [← (squaredRightIntegrand_perron hXpos).tsum_eq] at hFormula
  exact hFormula

theorem norm_squaredWeight_error_le {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) :
    ‖(∑' n : ℕ, (Λ n : ℂ) * paperSquaredWeight ((n : ℝ) / X)) - (13 / 6 : ℂ) * X‖ ≤
      240 * Real.sqrt X + 3000 * X ^ (1 / 4 : ℝ) := by
  have hXpos : 0 < X := by linarith
  rw [squaredWeight_explicit_formula hX grh]
  have hRearrange :
      (13 / 6 : ℂ) * X -
        (∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p)) +
          squaredLeftRemainder X - (13 / 6 : ℂ) * X =
        -(∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p)) +
          squaredLeftRemainder X := by ring
  rw [hRearrange]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa only [norm_neg] using norm_scaledSquaredMellin_zero_tsum_le hXpos grh)
    (norm_squaredLeftRemainder_le hXpos grh))

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.squaredWeight_explicit_formula
#print axioms GoldbachAudit.PaperA.squaredWeight_explicit_formula
#check GoldbachAudit.PaperA.norm_squaredWeight_error_le
#print axioms GoldbachAudit.PaperA.norm_squaredWeight_error_le
