import PaperALocalActualRationalArcs

/-! The original rational-arc threshold 10^18 with only the necessary conductors. -/

noncomputable section

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem uniformRationalArcUnderLocalGRH {X : ℝ} (hX : (10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRHUpTo (⌊Real.sqrt X⌋₊ : ℝ))
    {h : ℕ} (hh : 0 < h) (hhQ : h ≤ ⌊Real.sqrt X⌋₊)
    (A : ℤ) (hCop : A.natAbs.Coprime h) {beta : ℝ}
    (hBeta : |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) :
    ‖mangoldtSum X ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ ≤
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X := by
  have : NeZero h := ⟨hh.ne'⟩
  have grhH : PrimitiveDirichletGRHUpTo (h : ℝ) :=
    PrimitiveDirichletGRHUpTo.mono grh (Nat.cast_le.mpr hhQ)
  exact ((paperRationalArc_error_cost_under_grh_local (by linarith) grhH A hCop beta).trans_lt
    (by simpa only [paperNonunitCost] using
      (paperArc_total_scalar_budget_lt_thirtySeven hX hh hhQ (le_refl h) hBeta))).le

end GoldbachAudit.PaperA
