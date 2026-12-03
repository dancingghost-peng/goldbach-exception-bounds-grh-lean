import PaperALocalGRH
import PaperALocalDirichletKernel
import PaperALocalTwistedBounds
import PaperADirichletFiniteContour
import PaperATwistedDirichletHorizontalDecay
import PaperATwistedDirichletFormula

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open Complex Complex.Hadamard MeasureTheory Set Filter Finset ArithmeticFunction
open PaperADirichletFoundation PaperAZetaFoundation
open scoped Topology BigOperators

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue
variable {q : ℕ} [NeZero q]

theorem dirichletContour_truncated_residue_local {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (grh : (GoldbachAudit.PaperA.ModulusGRH q))
    {T : ℝ} (hT : 0 < T)
    (hAvoid : ∀ rho : ℂ, paperCompletedL χ rho = 0 → |rho.im| ≠ T)
    (H : ℂ → ℂ) (hH : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ H s) :
    realBoundary (fun s => -(logDeriv (DirichletCharacter.LFunction χ) s) * H s)
        (1 / 4) 2 (-T) T =
      ((2 * Real.pi : ℂ) * I) *
        (∑ rho ∈ dirichletHeightPoints hχ hPrimitive T,
          -((analyticOrderNatAt (paperCompletedL χ) rho : ℂ) * H rho)) := by
  have hInside : ∀ p ∈ dirichletHeightPoints hχ hPrimitive T,
      p.re ∈ Ioo (1 / 4 : ℝ) 2 ∧ p.im ∈ Ioo (-T) T := by
    intro p hp
    have hInfo := (mem_dirichletHeightPoints hχ hPrimitive T p).mp hp
    have hRe := paperCompletedL_zero_re_eq_half_local grh hχ hPrimitive hInfo.1
    exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp hInfo.2⟩
  have hPrincipal : ∀ p ∈ dirichletHeightPoints hχ hPrimitive T,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
        ∀ᶠ z in 𝓝[≠] p,
          -(logDeriv (DirichletCharacter.LFunction χ) z) * H z =
            -((analyticOrderNatAt (paperCompletedL χ) p : ℂ) * H p) / (z - p) + g z := by
    intro p hp
    have h0 := (paperCompletedL_zero_in_strip hχ hPrimitive
      ((mem_dirichletHeightPoints hχ hPrimitive T p).mp hp).1).1
    exact LFunction_weighted_zero_principal_part hχ h0 (hH p h0)
  have hAway : ∀ z ∈ uIcc (1 / 4 : ℝ) 2 ×ℂ uIcc (-T) T,
      z ∉ dirichletHeightPoints hχ hPrimitive T →
        AnalyticAt ℂ (fun s => -(logDeriv (DirichletCharacter.LFunction χ) s) * H s) z := by
    intro z hz hzS
    have hRect : z.re ∈ Icc (1 / 4 : ℝ) 2 ∧ z.im ∈ Icc (-T) T := by
      simpa only [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2),
        uIcc_of_le (by linarith : -T ≤ T), mem_reProdIm] using hz
    have hz0 : 0 < z.re := by linarith [hRect.1.1]
    have hL : DirichletCharacter.LFunction χ z ≠ 0 := by
      intro hZero
      have hCompletionZero := (paperCompletedL_zero_iff χ hz0).mpr hZero
      have hHeightLe : |z.im| ≤ T := abs_le.mpr hRect.2
      have hHeightLt : |z.im| < T := by
        rcases lt_or_eq_of_le hHeightLe with h | h
        · exact h
        · exact False.elim (hAvoid z hCompletionZero h)
      exact hzS ((mem_dirichletHeightPoints hχ hPrimitive T z).mpr ⟨hCompletionZero, hHeightLt⟩)
    have hAnalyticL := (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
    exact ((hAnalyticL.deriv.div hAnalyticL hL).neg).mul (hH z hz0)
  exact realBoundary_finite_residue (dirichletHeightPoints hχ hPrimitive T)
    (fun rho => -((analyticOrderNatAt (paperCompletedL χ) rho : ℂ) * H rho))
    (fun s => -(logDeriv (DirichletCharacter.LFunction χ) s) * H s)
    (1 / 4) 2 (-T) T hInside hAway hPrincipal

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation
variable {q : ℕ} [NeZero q]

theorem exists_twistedDirichletHorizontalEdge_bound_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ X B t delta : ℝ,
      1 ≤ X → 4 ≤ |t| → 0 < delta → delta ≤ 1 →
      1 / delta ≤ 32 * paperUq q t →
      (∀ p : PaperZeroIndex χ, delta ≤ |t - (divisorZeroIndex₀_val p).im|) →
      ‖twistedDirichletHorizontalEdge χ X B t‖ ≤
        twistedDirichletHorizontalBudget q X B C / |t| := by
  obtain ⟨C, hC, hLog⟩ := exists_horizontal_dirichlet_logDeriv_bound_local grh hχ hPrimitive
  refine ⟨C, hC, ?_⟩
  intro X B t delta hX hT hDelta hDeltaOne hReciprocal hSeparated
  have ht0 : 0 < |t| := by linarith
  have hDecay : 0 ≤ paperTwistedMellinDecayConstant B := paperTwistedMellinDecayConstant_nonneg B
  have hCoefficient : 0 ≤ twistedDirichletHorizontalCoefficient q C := by
    unfold twistedDirichletHorizontalCoefficient
    positivity
  have hU : 0 ≤ paperUq q t := by linarith [paperUq_ge_ten q t]
  have hLogCost : 2 * paperUq q t / delta ≤ 64 * paperUq q t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hReciprocal (show 0 ≤ 2 * paperUq q t by positivity)
    convert h using 1 <;> ring
  have hBudget : 64 * paperUq q t ^ 2 + C * Real.log (|t| + 2) + 2 ≤
      twistedDirichletHorizontalCoefficient q C * |t| := by
    have h := dirichlet_horizontal_log_budget_le_linear (q := q) (t := |t|) hT hC.le
    simpa only [paperUq, abs_abs] using h
  have hPoint (sigma : ℝ) (hLo : 1 / 4 ≤ sigma) (hHi : sigma ≤ 2) :
      ‖twistedDirichletContourIntegrand χ X B ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        paperTwistedMellinDecayConstant B * X ^ 2 *
          twistedDirichletHorizontalCoefficient q C / |t| := by
    have hLogPoint := hLog sigma t delta hLo hHi hDelta hDeltaOne hSeparated
    have hLogLinear : ‖logDeriv (DirichletCharacter.LFunction χ) ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        twistedDirichletHorizontalCoefficient q C * |t| := by linarith
    have hPower : ‖(X : ℂ) ^ ((sigma : ℂ) + (t : ℂ) * I)‖ ≤ X ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < X)]
      norm_num
      have h := Real.rpow_le_rpow_of_exponent_le hX hHi
      simpa only [Real.rpow_two] using h
    have hMellin := norm_paperTwistedMellin_horizontal_le B hLo hHi ht0
    unfold twistedDirichletContourIntegrand scaledTwistedMellin
    rw [norm_mul, norm_neg, norm_mul]
    calc
      _ ≤ (twistedDirichletHorizontalCoefficient q C * |t|) *
          (X ^ 2 * (paperTwistedMellinDecayConstant B / t ^ 2)) :=
        mul_le_mul hLogLinear
          (mul_le_mul hPower hMellin (norm_nonneg _) (sq_nonneg X))
          (by positivity) (by positivity)
      _ = _ := by rw [← sq_abs t]; field_simp
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1 / 4 : ℝ)) (b := (2 : ℝ))
    (C := paperTwistedMellinDecayConstant B * X ^ 2 *
      twistedDirichletHorizontalCoefficient q C / |t|)
    (f := fun sigma : ℝ => twistedDirichletContourIntegrand χ X B ((sigma : ℂ) + (t : ℂ) * I))
    (fun sigma hSigma => by
      rw [uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2)] at hSigma
      exact hPoint sigma hSigma.1.le hSigma.2)
  change ‖twistedDirichletHorizontalEdge χ X B t‖ ≤ _
  unfold twistedDirichletHorizontalEdge
  convert hInt using 1
  norm_num [twistedDirichletHorizontalBudget]
  ring

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation
variable {q : ℕ} [NeZero q]

theorem exists_twistedDirichletHorizontalEdges_tendsto_zero_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n : ℕ, (n : ℝ) + 4 < T n) ∧
      (∀ n rho, paperCompletedL χ rho = 0 → |rho.im| ≠ T n) ∧
      ∀ X B : ℝ, 1 ≤ X →
        Tendsto (fun n => twistedDirichletHorizontalEdge χ X B (T n)) atTop (𝓝 0) ∧
          Tendsto (fun n => twistedDirichletHorizontalEdge χ X B (-T n)) atTop (𝓝 0) := by
  classical
  have hSelections (n : ℕ) := exists_symmetric_dirichlet_separated_height_local grh hχ hPrimitive
    (a := (n : ℝ) + 4) (by positivity)
  choose T hT delta hDelta hDeltaOne hReciprocal hSeparated hNegative using hSelections
  have hLower (n : ℕ) : (n : ℝ) + 4 < T n := (hT n).1
  have hFour (n : ℕ) : 4 ≤ T n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith [hLower n]
  have hTendsto : Tendsto T atTop atTop := by
    apply tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ T n by linarith [hLower n])
    exact tendsto_natCast_atTop_atTop
  refine ⟨T, hTendsto, hLower, ?_, ?_⟩
  · intro n rho hZero hHeight
    obtain ⟨p, hp⟩ := paperCompletedL_zero_has_index hχ hZero
    have hIm := congrArg Complex.im hp
    norm_num [dirichletZeroPoint] at hIm
    have hAbs : rho.im = T n ∨ rho.im = -T n := (abs_eq (by linarith [hFour n])).mp hHeight
    rcases hAbs with hPos | hNeg
    · have h := hSeparated n p
      rw [hIm, hPos, sub_self, abs_zero] at h
      linarith [hDelta n]
    · have h := hNegative n p
      rw [hIm, hNeg, sub_self, abs_zero] at h
      linarith [hDelta n]
  · intro X B hX
    obtain ⟨C, hC, hBound⟩ := exists_twistedDirichletHorizontalEdge_bound_local grh hχ hPrimitive
    have hBudgetTendsto : Tendsto
        (fun n => twistedDirichletHorizontalBudget q X B C / T n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).comp hTendsto :
          Tendsto (fun n => twistedDirichletHorizontalBudget q X B C * (T n)⁻¹)
            atTop (𝓝 (twistedDirichletHorizontalBudget q X B C * 0)))
    constructor
    · apply squeeze_zero_norm _ hBudgetTendsto
      intro n
      have h := hBound X B (T n) (delta n) hX
        (by simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using hFour n)
        (hDelta n) (hDeltaOne n) (hReciprocal n) (hSeparated n)
      simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using h
    · apply squeeze_zero_norm _ hBudgetTendsto
      intro n
      have hRecip : 1 / delta n ≤ 32 * paperUq q (-T n) := by
        simpa [paperUq, abs_neg] using hReciprocal n
      have h := hBound X B (-T n) (delta n) hX
        (by simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using hFour n)
        (hDelta n) (hDeltaOne n) hRecip (hNegative n)
      simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using h

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter ArithmeticFunction
open scoped Topology LSeries.notation
open PaperADirichletFoundation PaperARectangleDecomposition
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem twistedDirichlet_contour_infinite_local {X : ℝ} (hX : 1 ≤ X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    twistedVerticalIntegralValue (twistedDirichletVerticalIntegrand χ X B 2) =
      -(∑' p : PaperZeroIndex χ, scaledTwistedMellin X B (dirichletZeroPoint χ p)) +
        twistedDirichletLeftRemainder χ X B := by
  have hXpos : 0 < X := by linarith
  obtain ⟨T, hT, hLower, hAvoid, hEdges⟩ :=
    exists_twistedDirichletHorizontalEdges_tendsto_zero_local grh hχ hPrimitive
  have hTpos (n : ℕ) : 0 < T n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith [hLower n]
  have hNeg : Tendsto (fun n => -(T n)) atTop atBot := tendsto_neg_atTop_atBot.comp hT
  have hRight := intervalIntegral_tendsto_integral
    (twistedDirichletVerticalIntegrand_right_integrable χ B hXpos) hNeg hT
  have hLeft := intervalIntegral_tendsto_integral
    (twistedDirichlet_quarter_integrable_and_budget_local hXpos grh hχ hPrimitive B).1 hNeg hT
  have hIconst : Tendsto (fun _ : ℕ => (I : ℂ)) atTop (𝓝 I) := tendsto_const_nhds
  have hBoundary := (((hEdges X B hX).2.sub (hEdges X B hX).1).add
    (hIconst.mul hRight)).sub (hIconst.mul hLeft)
  have hNormSum := (scaledTwistedMellin_nonprincipal_zero_norm_bound_local hXpos grh hχ hPrimitive B).1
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
    have hFinite := dirichletContour_truncated_residue_local hχ hPrimitive grh (hTpos n)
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

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter ArithmeticFunction
open scoped Topology LSeries.notation
open PaperADirichletFoundation PaperARectangleDecomposition
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem twistedDirichlet_explicit_formula_local {X : ℝ} (hX : 1 ≤ X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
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
  exact twistedDirichlet_contour_infinite_local hX grh hχ hPrimitive B

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter ArithmeticFunction
open scoped Topology LSeries.notation
open PaperADirichletFoundation PaperARectangleDecomposition
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem norm_twistedDirichlet_sum_le_44_32_local {X : ℝ} (hX : 1 ≤ X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    ‖∑' n : ℕ, (↗χ * ↗Λ) n * paperTwistedWeight B ((n : ℝ) / X)‖ ≤
      44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget q (7 * (1 + |B|)) +
        32 * X ^ (1 / 4 : ℝ) * Real.sqrt (1 + |B|) * mellinLogBudget q (7 * (1 + |B|)) := by
  rw [twistedDirichlet_explicit_formula_local hX grh hχ hPrimitive B]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa only [norm_neg] using
      (norm_scaledTwistedMellin_nonprincipal_zero_tsum_le_local (by linarith : 0 < X) grh hχ hPrimitive B))
    (twistedDirichlet_quarter_integrable_and_budget_local (by linarith : 0 < X) grh hχ hPrimitive B).2)

end GoldbachAudit.PaperA
