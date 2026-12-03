import PaperADirichletHorizontalHeights
import PaperADirichletHorizontalLogDeriv
import PaperASquaredHorizontalDecay
import PaperATwistedContourBase
import PaperATwistedMellinDecay

/-! Actual vanishing symmetric horizontal edges for a fixed primitive character and phase. -/

noncomputable section

set_option autoImplicit false

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation

namespace GoldbachAudit.PaperA

variable {q : ℕ} [NeZero q]

def twistedDirichletHorizontalEdge (χ : DirichletCharacter ℂ q) (X B t : ℝ) : ℂ :=
  ∫ sigma in (1 / 4 : ℝ)..2,
    twistedDirichletContourIntegrand χ X B ((sigma : ℂ) + (t : ℂ) * I)

def twistedDirichletHorizontalCoefficient (q : ℕ) (C : ℝ) : ℝ :=
  18458 + 128 * Real.log (q : ℝ) ^ 2 + 2 * C

def twistedDirichletHorizontalBudget (q : ℕ) (X B C : ℝ) : ℝ :=
  (7 / 4 : ℝ) * paperTwistedMellinDecayConstant B * X ^ 2 *
    twistedDirichletHorizontalCoefficient q C

theorem dirichlet_horizontal_log_budget_le_linear {t C : ℝ}
    (hT : 4 ≤ t) (hC : 0 ≤ C) :
    64 * paperUq q t ^ 2 + C * Real.log (|t| + 2) + 2 ≤
      twistedDirichletHorizontalCoefficient q C * t := by
  have ht0 : 0 ≤ t := by linarith
  have hOne := horizontal_log_budget_le_linear (t := t) (C := 0) hT (by norm_num)
  have hIdentity : paperUq q t = paperUq 1 t + Real.log (q : ℝ) := by
    rw [paperUq_eq_log_sum q t, paperUq_eq_log_sum 1 t]
    norm_num
    ring
  have hSquare : paperUq q t ^ 2 ≤ 2 * paperUq 1 t ^ 2 + 2 * Real.log (q : ℝ) ^ 2 := by
    rw [hIdentity]
    nlinarith [sq_nonneg (paperUq 1 t - Real.log (q : ℝ))]
  have hLog : Real.log (|t| + 2) ≤ 2 * t := by
    rw [abs_of_nonneg ht0]
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < t + 2)
    linarith
  have hCLog := mul_le_mul_of_nonneg_left hLog hC
  have hConst := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ t by linarith)
    (show (0 : ℝ) ≤ 128 * Real.log (q : ℝ) ^ 2 by positivity)
  unfold twistedDirichletHorizontalCoefficient
  nlinarith

theorem exists_twistedDirichletHorizontalEdge_bound
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ X B t delta : ℝ,
      1 ≤ X → 4 ≤ |t| → 0 < delta → delta ≤ 1 →
      1 / delta ≤ 32 * paperUq q t →
      (∀ p : PaperZeroIndex χ, delta ≤ |t - (divisorZeroIndex₀_val p).im|) →
      ‖twistedDirichletHorizontalEdge χ X B t‖ ≤
        twistedDirichletHorizontalBudget q X B C / |t| := by
  obtain ⟨C, hC, hLog⟩ := exists_horizontal_dirichlet_logDeriv_bound grh hχ hPrimitive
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

theorem exists_twistedDirichletHorizontalEdges_tendsto_zero
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n : ℕ, (n : ℝ) + 4 < T n) ∧
      (∀ n rho, paperCompletedL χ rho = 0 → |rho.im| ≠ T n) ∧
      ∀ X B : ℝ, 1 ≤ X →
        Tendsto (fun n => twistedDirichletHorizontalEdge χ X B (T n)) atTop (𝓝 0) ∧
          Tendsto (fun n => twistedDirichletHorizontalEdge χ X B (-T n)) atTop (𝓝 0) := by
  classical
  have hSelections (n : ℕ) := exists_symmetric_dirichlet_separated_height grh hχ hPrimitive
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
    obtain ⟨C, hC, hBound⟩ := exists_twistedDirichletHorizontalEdge_bound grh hχ hPrimitive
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

#check GoldbachAudit.PaperA.exists_twistedDirichletHorizontalEdges_tendsto_zero
#print axioms GoldbachAudit.PaperA.exists_twistedDirichletHorizontalEdges_tendsto_zero
