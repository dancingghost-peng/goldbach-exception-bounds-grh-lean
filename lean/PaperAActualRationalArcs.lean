import PaperAActualPrimitiveErrors
import PaperACharacterError
import PaperAArcConstantBudget
import PaperALatticeArcNumericalBounds

/-! Actual uniform rational-arc errors from GRH and the proved character expansion. -/

noncomputable section

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperRationalArc_error_cost_under_grh {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) {h : ℕ} [NeZero h]
    (A : ℤ) (hCop : A.natAbs.Coprime h) (beta : ℝ) :
    ‖mangoldtSum X ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ ≤
      Real.sqrt (Nat.totient h) *
        ((44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|)) *
          mellinLogBudget h (7 * (1 + X * |beta|))) +
        paperNonunitCost X h * (Real.sqrt (Nat.totient h) + 1) := by
  obtain ⟨a, ha⟩ := paperIntUnit_exists A hCop
  rw [← paperFiniteRationalSum_eq_mangoldtSum_int X beta a A ha]
  have hBound := paperRationalCharacter_error_of_primitive_bounds hX beta a
    (paperContinuousTerm X beta)
    (E := (44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|)) *
      mellinLogBudget h (7 * (1 + X * |beta|)))
    (by
      have hX0 : 0 < X := by linarith
      have hL := mellinLogBudget_ge_ten (q := h) (by positivity : 0 < 7 * (1 + X * |beta|))
      have hL0 : 0 ≤ mellinLogBudget h (7 * (1 + X * |beta|)) := by linarith
      exact mul_nonneg (by positivity) hL0)
    (paperFinitePrimitive_error_le_level hX grh beta)
  calc
    _ ≤ _ := hBound
    _ = _ := by ring

theorem paperRationalArc_error_lt_thirtySeven {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRH) {h : ℕ} (hh : 0 < h)
    (hhQ : h ≤ ⌊Real.sqrt X⌋₊) (A : ℤ) (hCop : A.natAbs.Coprime h)
    {beta : ℝ} (hBeta : |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) :
    ‖mangoldtSum X ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ <
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X := by
  have : NeZero h := ⟨hh.ne'⟩
  exact (paperRationalArc_error_cost_under_grh (by linarith) grh A hCop beta).trans_lt
    (by simpa only [paperNonunitCost] using
      (paperArc_total_scalar_budget_lt_thirtySeven (by linarith) hh hhQ (le_refl h) hBeta))

theorem paperRationalArc_lattice_error_lt_thirtySeven {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRH) {h : ℕ} (hh : 0 < h)
    (A : ℤ) (hCop : A.natAbs.Coprime h) (beta : ℝ)
    (hScale : (h : ℝ) * (1 + X * |beta|) ≤ Real.sqrt (2 * X)) :
    ‖mangoldtSum X ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ <
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X := by
  have : NeZero h := ⟨hh.ne'⟩
  exact (paperRationalArc_error_cost_under_grh (by linarith) grh A hCop beta).trans_lt
    (by simpa only [paperNonunitCost] using
      (paperLatticeArc_total_scalar_budget_for_beta hX hh (le_refl h) hScale))

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperRationalArc_error_cost_under_grh
#print axioms GoldbachAudit.PaperA.paperRationalArc_error_lt_thirtySeven
#print axioms GoldbachAudit.PaperA.paperRationalArc_lattice_error_lt_thirtySeven
