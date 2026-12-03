import PaperAFullDyadic

/-! Construction of the formerly missing circleMethod argument, using the
actual residual and the proved GRH estimates. -/

noncomputable section
open MeasureTheory
set_option autoImplicit false
namespace GoldbachAudit.PaperA

theorem circleMethod_proved (grh : PrimitiveDirichletGRH) (X : ℝ)
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    DyadicFourierBounds X (paperResidual X (paperMajorModel X)) := by
  have hX0 : 0 < X := by linarith
  have hP := paperMajorModel_memLp X 4
  have hMajor := paperMajorArc_bound_under_grh hX grh
  have hMinor := paperMinorArc_bound_under_grh hX grh
  have hArc : ∀ᵐ t ∂AddCircle.haarAddCircle,
      ‖mangoldtSum X t - paperMajorModel X t‖ ^ 2 ≤ 15 * (X * Real.sqrt X * Real.log X ^ 2) ∨
        (paperMajorModel X t = 0 ∧ ‖mangoldtSum X t‖ ^ 2 ≤
          1945 * (X * Real.sqrt X * Real.log X ^ 2)) := by
    apply Filter.Eventually.of_forall
    intro t
    by_cases ht : t ∈ paperMajorArcs X
    · exact Or.inl (hMajor t ht)
    · exact Or.inr ⟨paperMajorModel_eq_zero_of_not_mem ht, hMinor t ht⟩
  apply paperResidual_fourierBounds hX0 (paperMajorModel X) hP
    (paperSingularSeries X) (fun _n => arcTailCost X)
    (fun _n => 2 * Real.sqrt (2 * X) * Real.log (2 * X) ^ 2)
    (paperSingularSeries_actual_dyadic_lower hX)
  · intro n _ _ _
    exact paperMajorModel_tail_budget (by linarith) n
  · intro n hnX hn2X _ hnException
    have hn2 : 2 ≤ n := by
      have hn1 : (1 : ℝ) < n := by linarith
      exact_mod_cast hn1
    exact primePowerCoefficient_dyadic_le (by linarith) n hn2 hn2X hnException
  · intro n _ _ _
    simpa only [primePowerCost] using paperLossBound hX
  · exact residualIntegralEnergyAtScale (mangoldtSum X) (paperMajorModel X)
      (mangoldtSum_memLp X 4) hP (by linarith) hArc
      (paperMangoldtSum_energy_budget_under_grh hX grh)
      (paperMajorModel_square_integral_budget hX)

theorem dyadicCountWithConstructedCircleMethod (grh : PrimitiveDirichletGRH)
    (X : ℝ) (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) * (Real.sqrt X * Real.log X ^ 3)⌋ :=
  dyadicCountUnderGRH (fun Z => paperResidual Z (paperMajorModel Z)) circleMethod_proved grh X hX

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.circleMethod_proved
#print axioms GoldbachAudit.PaperA.circleMethod_proved
#check GoldbachAudit.PaperA.dyadicCountWithConstructedCircleMethod
#print axioms GoldbachAudit.PaperA.dyadicCountWithConstructedCircleMethod
