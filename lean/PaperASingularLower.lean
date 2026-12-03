import PaperABEulerLower
import PaperASingularStrictTransfer

/-!
The actual singular-series endpoint of Paper A. The B estimates, finite
prime products, Euler limit, Ramanujan formula and tails are all proved
in the imported modules, and none is an extra theorem premise here.
-/

noncomputable section

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperSingular_actual_strict_lower {N H : ℕ} (hN : 0 < N) (hEven : Even N)
    (hH : 1200000 ≤ H) :
    (13 / 10 : ℝ) < ∑ h ∈ Finset.Icc 1 H, paperSingularTerm h N :=
  paperSingular_strict_lower_from_B hN hEven hH
    (fun T hT => (paperCoprimeMobiusPhiSum_pos N T hEven hT).le)
    (fun T hT => paperCoprimeMobiusPhiSum_gt_thirteen_twentieths N T hEven hT)

theorem paperSingularSeries_actual_strict_lower {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) {N : ℕ} (hN : 0 < N) (hEven : Even N) :
    (13 / 10 : ℝ) < paperSingularSeries X N :=
  paperSingularSeries_strict_lower_from_B hX hN hEven
    (fun T hT => (paperCoprimeMobiusPhiSum_pos N T hEven hT).le)
    (fun T hT => paperCoprimeMobiusPhiSum_gt_thirteen_twentieths N T hEven hT)

/-- The exact hSeries input for every dyadic endpoint in the paper's range. -/
theorem paperSingularSeries_actual_dyadic_lower {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (N : ℕ) (hNX : X < (N : ℝ))
    (_hN2X : (N : ℝ) ≤ 2 * X) (hEven : Even N) :
    (13 / 10 : ℝ) ≤ paperSingularSeries X N := by
  have hNReal : (0 : ℝ) < N := by linarith
  have hN : 0 < N := by exact_mod_cast hNReal
  exact (paperSingularSeries_actual_strict_lower hX hN hEven).le

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperSingular_actual_strict_lower
#print axioms GoldbachAudit.PaperA.paperSingular_actual_strict_lower
#check GoldbachAudit.PaperA.paperSingularSeries_actual_strict_lower
#print axioms GoldbachAudit.PaperA.paperSingularSeries_actual_strict_lower
#check GoldbachAudit.PaperA.paperSingularSeries_actual_dyadic_lower
#print axioms GoldbachAudit.PaperA.paperSingularSeries_actual_dyadic_lower
