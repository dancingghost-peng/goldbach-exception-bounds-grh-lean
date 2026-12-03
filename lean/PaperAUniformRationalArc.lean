import PaperAActualRationalArcs

/-! The uniform rational-arc theorem on its full stated manuscript range X>=10^18. -/

noncomputable section
set_option autoImplicit false
namespace GoldbachAudit.PaperA

theorem uniformRationalArcUnderGRH {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRH) {h : ℕ} (hh : 0 < h)
    (hhQ : h ≤ ⌊Real.sqrt X⌋₊) (A : ℤ) (hCop : A.natAbs.Coprime h)
    {beta : ℝ} (hBeta : |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) :
    ‖mangoldtSum X ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ <
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X := by
  let : NeZero h := ⟨hh.ne'⟩
  exact (paperRationalArc_error_cost_under_grh (by linarith) grh A hCop beta).trans_lt
    (by simpa only [paperNonunitCost] using
      (paperArc_total_scalar_budget_lt_thirtySeven hX hh hhQ (le_refl h) hBeta))

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.uniformRationalArcUnderGRH
#print axioms GoldbachAudit.PaperA.uniformRationalArcUnderGRH
