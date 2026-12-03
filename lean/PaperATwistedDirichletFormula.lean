import PaperATwistedDirichletPerron
import PaperATwistedDirichletHorizontalDecay
import PaperADirichletZeroTruncation
import PaperATwistedZeroBounds
import PaperATwistedVerticalBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The actual primitive nonprincipal arbitrary-phase explicit formula, with the 44/32 error. -/

noncomputable section

set_option autoImplicit false

open Complex Complex.Hadamard MeasureTheory Set Filter ArithmeticFunction
open scoped Topology LSeries.notation
open PaperADirichletFoundation PaperARectangleDecomposition

namespace GoldbachAudit.PaperA

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem twistedDirichlet_contour_infinite {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    twistedVerticalIntegralValue (twistedDirichletVerticalIntegrand χ X B 2) =
      -(∑' p : PaperZeroIndex χ, scaledTwistedMellin X B (dirichletZeroPoint χ p)) +
        twistedDirichletLeftRemainder χ X B := by
  have hXpos : 0 < X := by linarith
  obtain ⟨T, hT, hLower, hAvoid, hEdges⟩ :=
    exists_twistedDirichletHorizontalEdges_tendsto_zero grh hχ hPrimitive
  have hTpos (n : ℕ) : 0 < T n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith [hLower n]
  have hNeg : Tendsto (fun n => -(T n)) atTop atBot := tendsto_neg_atTop_atBot.comp hT
  have hRight := intervalIntegral_tendsto_integral
    (twistedDirichletVerticalIntegrand_right_integrable χ B hXpos) hNeg hT
  have hLeft := intervalIntegral_tendsto_integral
    (twistedDirichlet_quarter_integrable_and_budget hXpos grh hχ hPrimitive B).1 hNeg hT
  have hIconst : Tendsto (fun _ : ℕ => (I : ℂ)) atTop (𝓝 I) := tendsto_const_nhds
  have hBoundary := (((hEdges X B hX).2.sub (hEdges X B hX).1).add
    (hIconst.mul hRight)).sub (hIconst.mul hLeft)
  have hNormSum := (scaledTwistedMellin_nonprincipal_zero_norm_bound hXpos grh hχ hPrimitive B).1
  have hSum : Summable (fun p : PaperZeroIndex χ =>
      scaledTwistedMellin X B (dirichletZeroPoint χ p)) := summable_norm_iff.mp hNormSum
  have hZeroLimit := dirichletHeightMultiplicitySum_tendsto hχ hPrimitive hSum hT
  have hFactor : Tendsto (fun _ : ℕ => ((2 * Real.pi : ℂ) * I)) atTop
      (𝓝 ((2 * Real.pi : ℂ) * I)) := tendsto_const_nhds
  have hResidue := hFactor.mul hZeroLimit.neg
  have hEq : (fun n => twistedDirichletHorizontalEdge χ X B (-(T n)) -
      twistedDirichletHorizontalEdge χ X B (T n) +
        I * (∫ t in -(T n)..T n, twistedDirichletVerticalIntegrand χ X B 2 t) -
        I * (∫ t in -(T n)..T n, twistedDirichletVerticalIntegrand χ X B (1 / 4) t)) =
      (fun n => ((2 * Real.pi : ℂ) * I) *
        -(∑ rho ∈ dirichletHeightPoints hχ hPrimitive (T n),
          (analyticOrderNatAt (paperCompletedL χ) rho : ℂ) * scaledTwistedMellin X B rho)) := by
    funext n
    have hFinite := dirichletContour_truncated_residue hχ hPrimitive grh (hTpos n)
      (hAvoid n) (scaledTwistedMellin X B)
      (fun s hs => scaledTwistedMellin_analyticAt hXpos B hs)
    simpa only [realBoundary, twistedDirichletHorizontalEdge, twistedDirichletVerticalIntegrand,
      twistedDirichletContourIntegrand, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_div, Complex.ofReal_one, Finset.sum_neg_distrib] using hFinite
  rw [hEq] at hBoundary
  have hLimit := tendsto_nhds_unique hBoundary hResidue
  simp only [zero_sub, zero_add, neg_zero] at hLimit
  have hCancel : (∫ t : ℝ, twistedDirichletVerticalIntegrand χ X B 2 t) -
      (∫ t : ℝ, twistedDirichletVerticalIntegrand χ X B (1 / 4) t) =
        (2 * Real.pi : ℂ) *
          -(∑' p : PaperZeroIndex χ, scaledTwistedMellin X B (dirichletZeroPoint χ p)) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc
      _ = I * (∫ t : ℝ, twistedDirichletVerticalIntegrand χ X B 2 t) -
          I * (∫ t : ℝ, twistedDirichletVerticalIntegrand χ X B (1 / 4) t) := by ring
      _ = _ := by rw [hLimit]; ring
  have hRightEq : (∫ t : ℝ, twistedDirichletVerticalIntegrand χ X B 2 t) =
      (2 * Real.pi : ℂ) *
        -(∑' p : PaperZeroIndex χ, scaledTwistedMellin X B (dirichletZeroPoint χ p)) +
          (∫ t : ℝ, twistedDirichletVerticalIntegrand χ X B (1 / 4) t) := by
    linear_combination hCancel
  unfold twistedDirichletLeftRemainder twistedVerticalIntegralValue
  rw [hRightEq]
  have hPi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by positivity : 0 < 2 * Real.pi))
  field_simp [hPi]

theorem twistedDirichlet_explicit_formula {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    (∑' n : ℕ, (↗χ * ↗Λ) n * paperTwistedWeight B ((n : ℝ) / X)) =
      -(∑' p : PaperZeroIndex χ, scaledTwistedMellin X B (dirichletZeroPoint χ p)) +
        twistedDirichletLeftRemainder χ X B := by
  have hPerron := paperTwistedWeight_dirichlet_perron χ B (by linarith : 0 < X)
  have hPerron' : HasSum
      (fun n : ℕ => (↗χ * ↗Λ) n * paperTwistedWeight B ((n : ℝ) / X))
      (twistedVerticalIntegralValue (twistedDirichletVerticalIntegrand χ X B 2)) := by
    simpa only [twistedVerticalIntegralValue, twistedDirichletVerticalIntegrand,
      twistedDirichletContourIntegrand, scaledTwistedMellin, mul_assoc,
      Complex.ofReal_ofNat] using hPerron
  rw [hPerron'.tsum_eq]
  exact twistedDirichlet_contour_infinite hX grh hχ hPrimitive B

theorem norm_twistedDirichlet_sum_le_44_32 {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    ‖∑' n : ℕ, (↗χ * ↗Λ) n * paperTwistedWeight B ((n : ℝ) / X)‖ ≤
      44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget q (7 * (1 + |B|)) +
        32 * X ^ (1 / 4 : ℝ) * Real.sqrt (1 + |B|) * mellinLogBudget q (7 * (1 + |B|)) := by
  rw [twistedDirichlet_explicit_formula hX grh hχ hPrimitive B]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa only [norm_neg] using
      (norm_scaledTwistedMellin_nonprincipal_zero_tsum_le (by linarith : 0 < X) grh hχ hPrimitive B))
    (twistedDirichlet_quarter_integrable_and_budget (by linarith : 0 < X) grh hχ hPrimitive B).2)

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.twistedDirichlet_contour_infinite
#print axioms GoldbachAudit.PaperA.twistedDirichlet_contour_infinite
#check GoldbachAudit.PaperA.twistedDirichlet_explicit_formula
#print axioms GoldbachAudit.PaperA.twistedDirichlet_explicit_formula
#check GoldbachAudit.PaperA.norm_twistedDirichlet_sum_le_44_32
#print axioms GoldbachAudit.PaperA.norm_twistedDirichlet_sum_le_44_32
