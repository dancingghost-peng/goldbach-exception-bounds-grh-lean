import GoldbachAudit.PaperAAssembly
import GoldbachAudit.PaperALoss
import GoldbachAudit.PaperAMajorModel

/-!
Paper A with its specific major-arc model and explicit loss expressions.
The L4 hypothesis on P, the prime-power estimate, and the real-scale loss
budget are supplied by proved theorems. Six analytic estimates remain:
the actual singular series, the model tail, the two arc bounds, and the two
separate L2 budgets. No GRH implication for these estimates is claimed here.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace GoldbachAudit.PaperA

/-- The dyadic conclusion for the paper's concrete functions, from six
remaining analytic estimates at the stated real scale. -/
theorem dyadicCountForActualModel {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (hSeries : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      (13 / 10 : ℝ) ≤ paperSingularSeries X n)
    (hTail : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ‖fourierCoeff (fun t => paperMajorModel X t ^ 2) (n : ℤ) -
        ((paperMainTerm X (n : ℝ) * paperSingularSeries X n : ℝ) : ℂ)‖ ≤ arcTailCost X)
    (hMajor : ∀ t ∈ paperMajorArcs X,
      ‖mangoldtSum X t - paperMajorModel X t‖ ^ 2 ≤
        15 * (X * Real.sqrt X * Real.log X ^ 2))
    (hMinor : ∀ t ∉ paperMajorArcs X,
      ‖mangoldtSum X t‖ ^ 2 ≤ 1945 * (X * Real.sqrt X * Real.log X ^ 2))
    (hSEnergy :
      (∫ t : AddCircle (1 : ℝ), ‖mangoldtSum X t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        (89 / 40 : ℝ) * (X * Real.log X))
    (hPEnergy :
      (∫ t : AddCircle (1 : ℝ), ‖paperMajorModel X t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        (211 / 100 : ℝ) * (X * Real.log X)) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ := by
  apply dyadicCountWithPrimePowerBound hX (paperMajorModel X)
    (paperMajorModel_memLp X 4) (paperSingularSeries X) (fun _n => arcTailCost X)
    hSeries hTail ?_ ?_ hSEnergy hPEnergy
  · intro n hnX hn2X hnEven
    simpa only [primePowerCost] using paperLossBound hX
  · apply Filter.Eventually.of_forall
    intro t
    by_cases ht : t ∈ paperMajorArcs X
    · exact Or.inl (hMajor t ht)
    · exact Or.inr ⟨paperMajorModel_eq_zero_of_not_mem ht, hMinor t ht⟩

end GoldbachAudit.PaperA
