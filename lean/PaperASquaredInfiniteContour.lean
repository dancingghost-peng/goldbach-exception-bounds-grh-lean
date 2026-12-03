import PaperASquaredZeroSum
import PaperASquaredVerticalBudget
import PaperASquaredPerron
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Passage from the actual finite-height contour to the infinite vertical lines. -/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set Filter ArithmeticFunction
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation PaperARectangleDecomposition

namespace GoldbachAudit.PaperA

def squaredRightIntegrand (X t : ℝ) : ℂ :=
  squaredContourIntegrand X ((2 : ℂ) + (t : ℂ) * I)

theorem squaredRightIntegrand_eq_tsum {X : ℝ} (_hX : 0 < X) (t : ℝ) :
    squaredRightIntegrand X t = ∑' n : ℕ, squaredPerronTerm X n t := by
  simp only [squaredPerronTerm, tsum_mul_right]
  change -(logDeriv riemannZeta _) * (_ * _) =
    LSeries (fun n => (Λ n : ℂ)) _ * _ * _
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by norm_num)]
  simp only [logDeriv, Pi.div_apply, neg_div]
  ring

theorem squaredRightIntegrand_continuous {X : ℝ} (hX : 0 < X) :
    Continuous (squaredRightIntegrand X) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs0 : 0 < s.re := by norm_num [s]
  have hs1 : s ≠ 1 := by intro h; have hr := congrArg Complex.re h; norm_num [s] at hr
  have hZeta : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by norm_num [s])
  have hZetaAnalytic : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
  have hContour : ContinuousAt (squaredContourIntegrand X) s :=
    (hZetaAnalytic.deriv.div hZetaAnalytic hZeta).continuousAt.neg.mul
      (scaledSquaredMellin_analyticAt hX hs0).continuousAt
  have hLine : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * I) := by fun_prop
  exact ContinuousAt.comp (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * I)
    (x := t) hContour hLine.continuousAt

theorem squaredRightIntegrand_integrable {X : ℝ} (hX : 0 < X) :
    Integrable (squaredRightIntegrand X) := by
  let S : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) (2 : ℂ) n‖
  have hSeries : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n => (Λ n : ℂ)) (2 : ℂ) n‖) :=
    (LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm
  apply (paperSquaredMellin_verticalIntegrable_two.norm.const_mul (S * X ^ 2)).mono'
    (squaredRightIntegrand_continuous hX).aestronglyMeasurable
  filter_upwards with t
  rw [squaredRightIntegrand_eq_tsum hX]
  have hNormSum : Summable (fun n : ℕ => ‖squaredPerronTerm X n t‖) := by
    simpa only [squaredPerronTerm_norm hX] using
      (hSeries.mul_right (X ^ 2)).mul_right
        ‖paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)‖
  calc
    _ ≤ ∑' n : ℕ, ‖squaredPerronTerm X n t‖ := norm_tsum_le_tsum_norm hNormSum
    _ = _ := by
      simp only [squaredPerronTerm_norm hX, tsum_mul_right, S, Complex.ofReal_ofNat]

theorem squaredRightIntegrand_perron {X : ℝ} (hX : 0 < X) :
    HasSum (fun n : ℕ => (Λ n : ℂ) * paperSquaredWeight ((n : ℝ) / X))
      ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, squaredRightIntegrand X t) := by
  simpa only [squaredRightIntegrand, squaredContourIntegrand, scaledSquaredMellin,
    mul_assoc] using paperSquaredWeight_perron hX

theorem squaredVerticalIntegrals_tendsto {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => ∫ t in -(T n)..T n, squaredRightIntegrand X t)
        atTop (𝓝 (∫ t : ℝ, squaredRightIntegrand X t)) ∧
      Tendsto (fun n => ∫ t in -(T n)..T n, squaredLeftIntegrand X t)
        atTop (𝓝 (∫ t : ℝ, squaredLeftIntegrand X t)) := by
  have hNeg : Tendsto (fun n => -(T n)) atTop atBot := tendsto_neg_atTop_atBot.comp hT
  exact ⟨intervalIntegral_tendsto_integral (squaredRightIntegrand_integrable hX) hNeg hT,
    intervalIntegral_tendsto_integral (squaredLeftIntegrand_integrable hX grh) hNeg hT⟩

theorem squaredContour_infinite_of_horizontal_tendsto {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hTpos : ∀ n, 0 < T n)
    (hAvoid : ∀ n rho, paperZetaCompletion rho = 0 → |rho.im| ≠ T n)
    (hBottom : Tendsto (fun n => ∫ sigma in (1 / 4 : ℝ)..2,
      squaredContourIntegrand X ((sigma : ℂ) + (-(T n) : ℂ) * I)) atTop (𝓝 0))
    (hTop : Tendsto (fun n => ∫ sigma in (1 / 4 : ℝ)..2,
      squaredContourIntegrand X ((sigma : ℂ) + ((T n : ℝ) : ℂ) * I)) atTop (𝓝 0)) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, squaredRightIntegrand X t) =
      (13 / 6 : ℂ) * X -
        (∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p)) +
          squaredLeftRemainder X := by
  have hVert := squaredVerticalIntegrals_tendsto hX grh hT
  have hIconst : Tendsto (fun _ : ℕ => (I : ℂ)) atTop (𝓝 I) := tendsto_const_nhds
  have hBoundary := ((hBottom.sub hTop).add (hIconst.mul hVert.1)).sub
    (hIconst.mul hVert.2)
  have hMain : Tendsto (fun _ : ℕ => (13 / 6 : ℂ) * X) atTop
      (𝓝 ((13 / 6 : ℂ) * X)) := tendsto_const_nhds
  have hFactor : Tendsto (fun _ : ℕ => ((2 * Real.pi : ℂ) * I)) atTop
      (𝓝 ((2 * Real.pi : ℂ) * I)) := tendsto_const_nhds
  have hResidue := hFactor.mul
    (hMain.sub (zetaHeightMultiplicitySum_tendsto hX grh hT))
  have hEq : (fun n =>
      (∫ sigma in (1 / 4 : ℝ)..2,
        squaredContourIntegrand X ((sigma : ℂ) + (-(T n) : ℂ) * I)) -
      (∫ sigma in (1 / 4 : ℝ)..2,
        squaredContourIntegrand X ((sigma : ℂ) + ((T n : ℝ) : ℂ) * I)) +
      I * (∫ t in -(T n)..T n, squaredRightIntegrand X t) -
      I * (∫ t in -(T n)..T n, squaredLeftIntegrand X t)) =
      (fun n => ((2 * Real.pi : ℂ) * I) * ((13 / 6 : ℂ) * X -
        ∑ rho ∈ zetaHeightPoints grh (T n),
          (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho)) := by
    funext n
    simpa only [realBoundary, squaredRightIntegrand, squaredLeftIntegrand,
      Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one] using
      squaredContour_truncated_residue hX (hTpos n) grh (hAvoid n)
  rw [hEq] at hBoundary
  have hLimit := tendsto_nhds_unique hBoundary hResidue
  simp only [zero_sub, zero_add, neg_zero] at hLimit
  unfold squaredLeftRemainder
  have hPi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (by positivity : 0 < 2 * Real.pi))
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hCancel :
      (∫ t : ℝ, squaredRightIntegrand X t) - (∫ t : ℝ, squaredLeftIntegrand X t) =
        (2 * Real.pi : ℂ) * ((13 / 6 : ℂ) * X -
          ∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p)) := by
    apply mul_left_cancel₀ hI
    calc
      _ = I * (∫ t : ℝ, squaredRightIntegrand X t) -
          I * (∫ t : ℝ, squaredLeftIntegrand X t) := by ring
      _ = _ := by rw [hLimit]; ring
  have hRight : (∫ t : ℝ, squaredRightIntegrand X t) =
      (2 * Real.pi : ℂ) * ((13 / 6 : ℂ) * X -
        ∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p)) +
          (∫ t : ℝ, squaredLeftIntegrand X t) := by
    linear_combination hCancel
  rw [hRight]
  field_simp [hPi]

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.squaredRightIntegrand_eq_tsum
#print axioms GoldbachAudit.PaperA.squaredRightIntegrand_eq_tsum
#check GoldbachAudit.PaperA.squaredRightIntegrand_continuous
#print axioms GoldbachAudit.PaperA.squaredRightIntegrand_continuous
#check GoldbachAudit.PaperA.squaredRightIntegrand_integrable
#print axioms GoldbachAudit.PaperA.squaredRightIntegrand_integrable
#check GoldbachAudit.PaperA.squaredRightIntegrand_perron
#print axioms GoldbachAudit.PaperA.squaredRightIntegrand_perron
#check GoldbachAudit.PaperA.squaredVerticalIntegrals_tendsto
#print axioms GoldbachAudit.PaperA.squaredVerticalIntegrals_tendsto
#check GoldbachAudit.PaperA.squaredContour_infinite_of_horizontal_tendsto
#print axioms GoldbachAudit.PaperA.squaredContour_infinite_of_horizontal_tendsto
