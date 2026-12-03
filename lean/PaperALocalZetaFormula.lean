import PaperALocalGRH
import PaperALocalZetaKernel
import PaperALocalTwistedBounds
import PaperALocalSquaredEnergy
import PaperAZetaTestContour
import PaperAZetaTestZeroTruncation
import PaperATwistedZetaHorizontalDecay
import PaperATwistedZetaFormula

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open Complex Complex.Hadamard MeasureTheory Set Filter Finset ArithmeticFunction
open PaperADirichletFoundation PaperAZetaFoundation
open scoped Topology BigOperators

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue

theorem sum_zetaTestPoleResidue_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (T : ℝ) (H : ℂ → ℂ) :
    (∑ rho ∈ squaredPoleFinset_local grh T, zetaTestPoleResidue H rho) =
      H 1 - ∑ rho ∈ zetaHeightPoints_local grh T,
        (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho := by
  classical
  rw [squaredPoleFinset_local, Finset.sum_insert (one_not_mem_zetaHeightPoints_local grh T)]
  have hSum : (∑ rho ∈ zetaHeightPoints_local grh T, zetaTestPoleResidue H rho) =
      -(∑ rho ∈ zetaHeightPoints_local grh T,
        (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro rho hp
    have hp1 : rho ≠ 1 := by intro h; exact one_not_mem_zetaHeightPoints_local grh T (h ▸ hp)
    simp only [zetaTestPoleResidue, ite_eq_right hp1]
  have hOne : zetaTestPoleResidue H 1 = H 1 := by simp [zetaTestPoleResidue]
  rw [hSum, hOne]
  ring

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue

theorem zetaTestContour_truncated_residue_local {T : ℝ}
    (H : ℂ → ℂ) (hAnalytic : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ H s) (hT : 0 < T)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1))
    (hAvoid : ∀ rho : ℂ, paperZetaCompletion rho = 0 → |rho.im| ≠ T) :
    realBoundary (zetaTestContourIntegrand H) (1 / 4) 2 (-T) T =
      ((2 * Real.pi : ℂ) * I) * (H 1 -
        ∑ rho ∈ zetaHeightPoints_local grh T,
          (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho) := by
  have hInside : ∀ p ∈ squaredPoleFinset_local grh T,
      p.re ∈ Ioo (1 / 4 : ℝ) 2 ∧ p.im ∈ Ioo (-T) T := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hp | hp
    · subst p
      norm_num
      exact hT
    · have hInfo := (mem_zetaHeightPoints_local grh T p).mp hp
      have hRe := paperZetaCompletion_zero_re_eq_half_local grh hInfo.1
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      exact abs_lt.mp hInfo.2
  have hPrincipal : ∀ p ∈ squaredPoleFinset_local grh T,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
        ∀ᶠ z in 𝓝[≠] p, zetaTestContourIntegrand H z = zetaTestPoleResidue H p / (z - p) + g z := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hp | hp
    · subst p
      simpa [zetaTestContourIntegrand, zetaTestPoleResidue] using
        zetaTest_pole_principal_part (hAnalytic 1 (by norm_num))
    · have hInfo := (mem_zetaHeightPoints_local grh T p).mp hp
      have hp1 : p ≠ 1 := by intro h; exact one_not_mem_zetaHeightPoints_local grh T (h ▸ hp)
      simpa only [zetaTestContourIntegrand, zetaTestPoleResidue, ite_eq_right hp1] using
        zetaTest_zero_principal_part
          (hAnalytic p (paperZetaCompletion_zero_in_strip hInfo.1).1) hInfo.1
  have hAway : ∀ z ∈ uIcc (1 / 4 : ℝ) 2 ×ℂ uIcc (-T) T,
      z ∉ squaredPoleFinset_local grh T → AnalyticAt ℂ (zetaTestContourIntegrand H) z := by
    intro z hz hzS
    have hRect : z.re ∈ Icc (1 / 4 : ℝ) 2 ∧ z.im ∈ Icc (-T) T := by
      simpa only [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2),
        uIcc_of_le (by linarith : -T ≤ T), mem_reProdIm] using hz
    have hz1 : z ≠ 1 := by
      intro h
      apply hzS
      simp [squaredPoleFinset_local, h]
    have hZeta : riemannZeta z ≠ 0 := by
      intro hZero
      have hReLt : z.re < 1 := by
        by_contra h
        exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt h) hZero
      have hCompZero := (paperZetaCompletion_zero_iff (by linarith [hRect.1.1]) hReLt).mpr hZero
      have hHeightLe : |z.im| ≤ T := abs_le.mpr hRect.2
      have hHeightLt : |z.im| < T := by
        rcases lt_or_eq_of_le hHeightLe with h | h
        · exact h
        · exact False.elim (hAvoid z hCompZero h)
      apply hzS
      exact Finset.mem_insert_of_mem ((mem_zetaHeightPoints_local grh T z).mpr ⟨hCompZero, hHeightLt⟩)
    have hAnalyticZeta : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hz1
    exact ((hAnalyticZeta.deriv.div hAnalyticZeta hZeta).neg).mul
      (hAnalytic z (by linarith [hRect.1.1]))
  have h := realBoundary_finite_residue (squaredPoleFinset_local grh T) (zetaTestPoleResidue H)
    (zetaTestContourIntegrand H) (1 / 4) 2 (-T) T hInside hAway hPrincipal
  rw [sum_zetaTestPoleResidue_local] at h
  exact h

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation

theorem zetaTestHeightMultiplicitySum_tendsto_local (H : ℂ → ℂ)
    (hSum : Summable (fun p : PaperZetaZeroIndex => H (zetaZeroPoint p)))
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => ∑ rho ∈ zetaHeightPoints_local grh (T n),
      (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho)
      atTop (𝓝 (∑' p : PaperZetaZeroIndex, H (zetaZeroPoint p))) := by
  have h := hSum.hasSum.comp (zetaHeightIndexFinset_tendsto_atTop_local grh hT)
  have hEq : (fun n => ∑ rho ∈ zetaHeightPoints_local grh (T n),
      (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho) =
      (fun n => ∑ p ∈ zetaHeightIndexFinset_local grh (T n), H (zetaZeroPoint p)) := by
    funext n
    exact zetaHeightMultiplicitySum_eq_indexSum_local grh (T n) H
  rw [hEq]
  exact h

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation

theorem twistedZetaHeightMultiplicitySum_tendsto_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (B : ℝ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => ∑ rho ∈ zetaHeightPoints_local grh (T n),
      (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledTwistedMellin X B rho)
      atTop (𝓝 (∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p))) :=
  zetaTestHeightMultiplicitySum_tendsto_local (scaledTwistedMellin X B)
    (summable_norm_iff.mp (scaledTwistedMellin_zeta_zero_norm_bound_local hX grh B).1) grh hT

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology

theorem exists_twistedZetaHorizontalEdge_bound_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X B t delta : ℝ, 1 ≤ X → 4 ≤ |t| → 0 < delta → delta ≤ 1 →
      1 / delta ≤ 16 * PaperADirichletFoundation.paperUq 1 t →
      (∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |t - (divisorZeroIndex₀_val p).im|) →
      ‖twistedZetaHorizontalEdge X B t‖ ≤ twistedZetaHorizontalBudget X B C / |t| := by
  obtain ⟨C, hC, hLog⟩ := exists_horizontal_zeta_logDeriv_bound_local grh
  refine ⟨C, hC, ?_⟩
  intro X B t delta hX hT hDelta hDeltaOne hReciprocal hSeparated
  have ht0 : 0 < |t| := by linarith
  have hDecay : 0 ≤ paperTwistedMellinDecayConstant B := paperTwistedMellinDecayConstant_nonneg B
  have htne : t ≠ 0 := by intro h; simp [h] at ht0
  have hU : 0 ≤ PaperADirichletFoundation.paperUq 1 t := by
    linarith [PaperADirichletFoundation.paperUq_ge_ten 1 t]
  have hLogCost : 2 * PaperADirichletFoundation.paperUq 1 t / delta ≤
      32 * PaperADirichletFoundation.paperUq 1 t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hReciprocal (show 0 ≤ 2 * PaperADirichletFoundation.paperUq 1 t by positivity)
    convert h using 1 <;> ring
  have hBudget : 32 * PaperADirichletFoundation.paperUq 1 t ^ 2 + C * Real.log (|t| + 2) + 6 ≤
      (4614 + 2 * C) * |t| := by
    have h := horizontal_log_budget_le_linear (t := |t|) hT hC.le
    simpa only [PaperADirichletFoundation.paperUq, abs_abs] using h
  have hPoint (sigma : ℝ) (hLo : 1 / 4 ≤ sigma) (hHi : sigma ≤ 2) :
      ‖twistedZetaContourIntegrand X B ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        paperTwistedMellinDecayConstant B * X ^ 2 * (4614 + 2 * C) / |t| := by
    have hLogPoint := hLog sigma t delta hLo hHi (by linarith) hDelta hDeltaOne hSeparated
    have hLogLinear : ‖logDeriv riemannZeta ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        (4614 + 2 * C) * |t| := by linarith
    have hPower : ‖(X : ℂ) ^ ((sigma : ℂ) + (t : ℂ) * I)‖ ≤ X ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < X)]
      norm_num
      have h := Real.rpow_le_rpow_of_exponent_le hX hHi
      simpa only [Real.rpow_two] using h
    have hMellin := norm_paperTwistedMellin_horizontal_le B hLo hHi ht0
    unfold twistedZetaContourIntegrand scaledTwistedMellin
    rw [norm_mul, norm_neg, norm_mul]
    calc
      _ ≤ ((4614 + 2 * C) * |t|) * (X ^ 2 * (paperTwistedMellinDecayConstant B / t ^ 2)) :=
        mul_le_mul hLogLinear
          (mul_le_mul hPower hMellin (norm_nonneg _) (sq_nonneg X))
          (by positivity) (by positivity)
      _ = _ := by
        rw [← sq_abs t]
        field_simp
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1 / 4 : ℝ)) (b := (2 : ℝ))
    (C := paperTwistedMellinDecayConstant B * X ^ 2 * (4614 + 2 * C) / |t|)
    (f := fun sigma : ℝ => twistedZetaContourIntegrand X B ((sigma : ℂ) + (t : ℂ) * I)) (fun sigma hSigma => by
      rw [uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2)] at hSigma
      exact hPoint sigma hSigma.1.le hSigma.2)
  change ‖twistedZetaHorizontalEdge X B t‖ ≤ _
  unfold twistedZetaHorizontalEdge
  convert hInt using 1
  norm_num [twistedZetaHorizontalBudget]
  ring

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology

theorem exists_twistedZetaHorizontalEdges_tendsto_zero_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n : ℕ, (n : ℝ) + 4 < T n) ∧
      (∀ n rho, PaperAZetaFoundation.paperZetaCompletion rho = 0 → |rho.im| ≠ T n) ∧
      ∀ X B : ℝ, 1 ≤ X →
        Tendsto (fun n => twistedZetaHorizontalEdge X B (T n)) atTop (𝓝 0) ∧
          Tendsto (fun n => twistedZetaHorizontalEdge X B (-T n)) atTop (𝓝 0) := by
  classical
  have hSelections (n : ℕ) := exists_symmetric_zeta_separated_height_local grh ((n : ℝ) + 4)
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
    obtain ⟨p, hp⟩ := PaperAZetaFoundation.paperZetaCompletion_zero_has_index hZero
    have hIm := congrArg Complex.im hp
    norm_num at hIm
    have hAbs : rho.im = T n ∨ rho.im = -T n := (abs_eq (by linarith [hFour n])).mp hHeight
    rcases hAbs with hPos | hNeg
    · have h := hSeparated n p
      rw [hIm, hPos, sub_self, abs_zero] at h
      linarith [hDelta n]
    · have h := hNegative n p
      rw [hIm, hNeg, sub_self, abs_zero] at h
      linarith [hDelta n]
  · intro X B hX
    obtain ⟨C, hC, hBound⟩ := exists_twistedZetaHorizontalEdge_bound_local grh
    have hBudgetTendsto := (twistedZetaHorizontalBudget_div_tendsto_zero X B C).comp hTendsto
    constructor
    · apply squeeze_zero_norm _ hBudgetTendsto
      intro n
      have h := hBound X B (T n) (delta n) hX (by simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using hFour n)
        (hDelta n) (hDeltaOne n) (hReciprocal n) (hSeparated n)
      simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using h
    · apply squeeze_zero_norm _ hBudgetTendsto
      intro n
      have hRecip : 1 / delta n ≤ 16 * PaperADirichletFoundation.paperUq 1 (-T n) := by
        simpa [PaperADirichletFoundation.paperUq, abs_neg] using hReciprocal n
      have h := hBound X B (-T n) (delta n) hX (by simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using hFour n)
        (hDelta n) (hDeltaOne n) hRecip (hNegative n)
      simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using h

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter ArithmeticFunction
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation PaperARectangleDecomposition

theorem twistedZeta_contour_infinite_local {X : ℝ} (hX : 1 ≤ X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (B : ℝ) :
    twistedVerticalIntegralValue (twistedZetaVerticalIntegrand X B 2) =
      scaledTwistedMellin X B 1 -
        (∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p)) +
          twistedZetaLeftRemainder X B := by
  have hXpos : 0 < X := by linarith
  obtain ⟨T, hT, hLower, hAvoid, hEdges⟩ := exists_twistedZetaHorizontalEdges_tendsto_zero_local grh
  have hTpos (n : ℕ) : 0 < T n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith [hLower n]
  have hNeg : Tendsto (fun n => -(T n)) atTop atBot := tendsto_neg_atTop_atBot.comp hT
  have hRight := intervalIntegral_tendsto_integral
    (twistedZetaVerticalIntegrand_right_integrable B hXpos) hNeg hT
  have hLeft := intervalIntegral_tendsto_integral
    (twistedZeta_quarter_integrable_and_budget_local hXpos grh B).1 hNeg hT
  have hIconst : Tendsto (fun _ : ℕ => (I : ℂ)) atTop (𝓝 I) := tendsto_const_nhds
  have hBoundary := (((hEdges X B hX).2.sub (hEdges X B hX).1).add
    (hIconst.mul hRight)).sub (hIconst.mul hLeft)
  have hZeroLimit := twistedZetaHeightMultiplicitySum_tendsto_local hXpos grh B hT
  have hMain : Tendsto (fun _ : ℕ => scaledTwistedMellin X B 1) atTop
      (𝓝 (scaledTwistedMellin X B 1)) := tendsto_const_nhds
  have hFactor : Tendsto (fun _ : ℕ => ((2 * Real.pi : ℂ) * I)) atTop
      (𝓝 ((2 * Real.pi : ℂ) * I)) := tendsto_const_nhds
  have hResidue := hFactor.mul (hMain.sub hZeroLimit)
  have hEq : (fun n => twistedZetaHorizontalEdge X B (-(T n)) - twistedZetaHorizontalEdge X B (T n) +
      I * (∫ t in -(T n)..T n, twistedZetaVerticalIntegrand X B 2 t) -
      I * (∫ t in -(T n)..T n, twistedZetaVerticalIntegrand X B (1 / 4) t)) =
      (fun n => ((2 * Real.pi : ℂ) * I) * (scaledTwistedMellin X B 1 -
        ∑ rho ∈ zetaHeightPoints_local grh (T n),
          (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledTwistedMellin X B rho)) := by
    funext n
    have hFinite := zetaTestContour_truncated_residue_local (scaledTwistedMellin X B)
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

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter ArithmeticFunction
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation PaperARectangleDecomposition

theorem twistedZeta_explicit_formula_local {X : ℝ} (hX : 1 ≤ X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (B : ℝ) :
    (∑' n : ℕ, (Λ n : ℂ) * paperTwistedWeight B ((n : ℝ) / X)) =
      scaledTwistedMellin X B 1 -
        (∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p)) +
          twistedZetaLeftRemainder X B := by
  have hPerron := paperTwistedWeight_zeta_perron B (by linarith : 0 < X)
  change HasSum (fun n : ℕ => (Λ n : ℂ) * paperTwistedWeight B ((n : ℝ) / X))
    (twistedVerticalIntegralValue (twistedZetaVerticalIntegrand X B 2)) at hPerron
  rw [hPerron.tsum_eq]
  exact twistedZeta_contour_infinite_local hX grh B

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter ArithmeticFunction
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation PaperARectangleDecomposition

theorem norm_twistedZeta_error_le_44_32_local {X : ℝ} (hX : 1 ≤ X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (B : ℝ) :
    ‖(∑' n : ℕ, (Λ n : ℂ) * paperTwistedWeight B ((n : ℝ) / X)) -
      scaledTwistedMellin X B 1‖ ≤
      44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget 1 (7 * (1 + |B|)) +
        32 * X ^ (1 / 4 : ℝ) * Real.sqrt (1 + |B|) * mellinLogBudget 1 (7 * (1 + |B|)) := by
  rw [twistedZeta_explicit_formula_local hX grh B]
  have hRearrange : scaledTwistedMellin X B 1 -
      (∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p)) +
        twistedZetaLeftRemainder X B - scaledTwistedMellin X B 1 =
      -(∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p)) +
        twistedZetaLeftRemainder X B := by ring
  rw [hRearrange]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa only [norm_neg, zetaZeroPoint] using
      (norm_scaledTwistedMellin_zeta_zero_tsum_le_local (by linarith : 0 < X) grh B))
    (twistedZeta_quarter_integrable_and_budget_local (by linarith : 0 < X) grh B).2)

end GoldbachAudit.PaperA
