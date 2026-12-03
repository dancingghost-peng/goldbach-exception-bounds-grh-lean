import PaperATwistedZetaPerron
import PaperATwistedZetaHorizontalDecay
import PaperAZetaTestContour
import PaperAZetaTestZeroTruncation
import PaperATwistedVerticalBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The actual arbitrary-phase zeta explicit formula and its 44/32 error. -/

noncomputable section

set_option autoImplicit false

open Complex Complex.Hadamard MeasureTheory Set Filter ArithmeticFunction
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation PaperARectangleDecomposition

namespace GoldbachAudit.PaperA

theorem twistedZeta_contour_infinite {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) (B : ℝ) :
    twistedVerticalIntegralValue (twistedZetaVerticalIntegrand X B 2) =
      scaledTwistedMellin X B 1 -
        (∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p)) +
          twistedZetaLeftRemainder X B := by
  have hXpos : 0 < X := by linarith
  obtain ⟨T, hT, hLower, hAvoid, hEdges⟩ := exists_twistedZetaHorizontalEdges_tendsto_zero grh
  have hTpos (n : ℕ) : 0 < T n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith [hLower n]
  have hNeg : Tendsto (fun n => -(T n)) atTop atBot := tendsto_neg_atTop_atBot.comp hT
  have hRight := intervalIntegral_tendsto_integral
    (twistedZetaVerticalIntegrand_right_integrable B hXpos) hNeg hT
  have hLeft := intervalIntegral_tendsto_integral
    (twistedZeta_quarter_integrable_and_budget hXpos grh B).1 hNeg hT
  have hIconst : Tendsto (fun _ : ℕ => (I : ℂ)) atTop (𝓝 I) := tendsto_const_nhds
  have hBoundary := (((hEdges X B hX).2.sub (hEdges X B hX).1).add
    (hIconst.mul hRight)).sub (hIconst.mul hLeft)
  have hZeroLimit := twistedZetaHeightMultiplicitySum_tendsto hXpos grh B hT
  have hMain : Tendsto (fun _ : ℕ => scaledTwistedMellin X B 1) atTop
      (𝓝 (scaledTwistedMellin X B 1)) := tendsto_const_nhds
  have hFactor : Tendsto (fun _ : ℕ => ((2 * Real.pi : ℂ) * I)) atTop
      (𝓝 ((2 * Real.pi : ℂ) * I)) := tendsto_const_nhds
  have hResidue := hFactor.mul (hMain.sub hZeroLimit)
  have hEq : (fun n => twistedZetaHorizontalEdge X B (-(T n)) - twistedZetaHorizontalEdge X B (T n) +
      I * (∫ t in -(T n)..T n, twistedZetaVerticalIntegrand X B 2 t) -
      I * (∫ t in -(T n)..T n, twistedZetaVerticalIntegrand X B (1 / 4) t)) =
      (fun n => ((2 * Real.pi : ℂ) * I) * (scaledTwistedMellin X B 1 -
        ∑ rho ∈ zetaHeightPoints grh (T n),
          (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledTwistedMellin X B rho)) := by
    funext n
    have hFinite := zetaTestContour_truncated_residue (scaledTwistedMellin X B)
      (fun s hs => scaledTwistedMellin_analyticAt hXpos B hs) (hTpos n) grh (hAvoid n)
    simpa only [realBoundary, twistedZetaHorizontalEdge, twistedZetaVerticalIntegrand,
      twistedZetaContourIntegrand, zetaTestContourIntegrand,
      Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one] using hFinite
  rw [hEq] at hBoundary
  have hLimit := tendsto_nhds_unique hBoundary hResidue
  simp only [zero_sub, zero_add, neg_zero] at hLimit
  have hCancel : (∫ t : ℝ, twistedZetaVerticalIntegrand X B 2 t) -
      (∫ t : ℝ, twistedZetaVerticalIntegrand X B (1 / 4) t) =
        (2 * Real.pi : ℂ) * (scaledTwistedMellin X B 1 -
          ∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p)) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc
      _ = I * (∫ t : ℝ, twistedZetaVerticalIntegrand X B 2 t) -
          I * (∫ t : ℝ, twistedZetaVerticalIntegrand X B (1 / 4) t) := by ring
      _ = _ := by rw [hLimit]; ring
  have hRightEq : (∫ t : ℝ, twistedZetaVerticalIntegrand X B 2 t) =
      (2 * Real.pi : ℂ) * (scaledTwistedMellin X B 1 -
        ∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p)) +
          (∫ t : ℝ, twistedZetaVerticalIntegrand X B (1 / 4) t) := by
    linear_combination hCancel
  unfold twistedZetaLeftRemainder twistedVerticalIntegralValue
  rw [hRightEq]
  have hPi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by positivity : 0 < 2 * Real.pi))
  field_simp [hPi]

theorem twistedZeta_explicit_formula {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) (B : ℝ) :
    (∑' n : ℕ, (Λ n : ℂ) * paperTwistedWeight B ((n : ℝ) / X)) =
      scaledTwistedMellin X B 1 -
        (∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p)) +
          twistedZetaLeftRemainder X B := by
  have hPerron := paperTwistedWeight_zeta_perron B (by linarith : 0 < X)
  change HasSum (fun n : ℕ => (Λ n : ℂ) * paperTwistedWeight B ((n : ℝ) / X))
    (twistedVerticalIntegralValue (twistedZetaVerticalIntegrand X B 2)) at hPerron
  rw [hPerron.tsum_eq]
  exact twistedZeta_contour_infinite hX grh B

theorem norm_twistedZeta_error_le_44_32 {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) (B : ℝ) :
    ‖(∑' n : ℕ, (Λ n : ℂ) * paperTwistedWeight B ((n : ℝ) / X)) -
      scaledTwistedMellin X B 1‖ ≤
      44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget 1 (7 * (1 + |B|)) +
        32 * X ^ (1 / 4 : ℝ) * Real.sqrt (1 + |B|) * mellinLogBudget 1 (7 * (1 + |B|)) := by
  rw [twistedZeta_explicit_formula hX grh B]
  have hRearrange : scaledTwistedMellin X B 1 -
      (∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p)) +
        twistedZetaLeftRemainder X B - scaledTwistedMellin X B 1 =
      -(∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p)) +
        twistedZetaLeftRemainder X B := by ring
  rw [hRearrange]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa only [norm_neg, zetaZeroPoint] using
      (norm_scaledTwistedMellin_zeta_zero_tsum_le (by linarith : 0 < X) grh B))
    (twistedZeta_quarter_integrable_and_budget (by linarith : 0 < X) grh B).2)

theorem scaledTwistedMellin_one (X B : ℝ) :
    scaledTwistedMellin X B 1 = (X : ℂ) *
      ∫ u in (0 : ℝ)..3, (paperWeight u : ℂ) * paperTwist B u := by
  simp only [scaledTwistedMellin, Complex.cpow_one, paperTwistedMellin,
    sub_self, Complex.cpow_zero, mul_one]

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.twistedZeta_explicit_formula
#print axioms GoldbachAudit.PaperA.twistedZeta_explicit_formula
#check GoldbachAudit.PaperA.norm_twistedZeta_error_le_44_32
#print axioms GoldbachAudit.PaperA.norm_twistedZeta_error_le_44_32
#check GoldbachAudit.PaperA.scaledTwistedMellin_one
#print axioms GoldbachAudit.PaperA.scaledTwistedMellin_one
