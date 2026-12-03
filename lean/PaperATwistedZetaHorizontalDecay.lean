import PaperASquaredHorizontalDecay
import PaperATwistedContourBase
import PaperATwistedMellinDecay

noncomputable section
set_option autoImplicit false
open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
namespace GoldbachAudit.PaperA

def twistedZetaHorizontalEdge (X B t : ℝ) : ℂ :=
  ∫ sigma in (1 / 4 : ℝ)..2,
    twistedZetaContourIntegrand X B ((sigma : ℂ) + (t : ℂ) * I)

def twistedZetaHorizontalBudget (X B C : ℝ) : ℝ :=
  (7 / 4 : ℝ) * paperTwistedMellinDecayConstant B * X ^ 2 * (4614 + 2 * C)

theorem exists_twistedZetaHorizontalEdge_bound
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X B t delta : ℝ, 1 ≤ X → 4 ≤ |t| → 0 < delta → delta ≤ 1 →
      1 / delta ≤ 16 * PaperADirichletFoundation.paperUq 1 t →
      (∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |t - (divisorZeroIndex₀_val p).im|) →
      ‖twistedZetaHorizontalEdge X B t‖ ≤ twistedZetaHorizontalBudget X B C / |t| := by
  obtain ⟨C, hC, hLog⟩ := exists_horizontal_zeta_logDeriv_bound grh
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

theorem twistedZetaHorizontalBudget_div_tendsto_zero (X B C : ℝ) :
    Tendsto (fun t : ℝ => twistedZetaHorizontalBudget X B C / t) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using
    (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
      Tendsto (fun t : ℝ => twistedZetaHorizontalBudget X B C * t⁻¹) atTop
        (𝓝 (twistedZetaHorizontalBudget X B C * 0)))

/-- Actual symmetric contours tending to infinity, with both horizontal
edges vanishing for every manuscript scale X >= 1. -/
theorem exists_twistedZetaHorizontalEdges_tendsto_zero
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n : ℕ, (n : ℝ) + 4 < T n) ∧
      (∀ n rho, PaperAZetaFoundation.paperZetaCompletion rho = 0 → |rho.im| ≠ T n) ∧
      ∀ X B : ℝ, 1 ≤ X →
        Tendsto (fun n => twistedZetaHorizontalEdge X B (T n)) atTop (𝓝 0) ∧
          Tendsto (fun n => twistedZetaHorizontalEdge X B (-T n)) atTop (𝓝 0) := by
  classical
  have hSelections (n : ℕ) := exists_symmetric_zeta_separated_height grh ((n : ℝ) + 4)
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
    obtain ⟨C, hC, hBound⟩ := exists_twistedZetaHorizontalEdge_bound grh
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





#check GoldbachAudit.PaperA.exists_twistedZetaHorizontalEdges_tendsto_zero
#print axioms GoldbachAudit.PaperA.exists_twistedZetaHorizontalEdges_tendsto_zero

