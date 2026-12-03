import PaperATwistedContourBase
import PaperATwistedMellinBounds

/-! Actual quarter-line integrals and their 32 X^(1/4) sqrt(D) b budgets. -/

noncomputable section
open MeasureTheory Complex
open PaperADirichletFoundation PaperAZetaFoundation
set_option autoImplicit false

namespace GoldbachAudit.PaperA

def twistedVerticalIntegralValue (f : ℝ → ℂ) : ℂ := (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, f t

def twistedDirichletLeftRemainder {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X B : ℝ) : ℂ :=
  twistedVerticalIntegralValue (twistedDirichletVerticalIntegrand χ X B (1 / 4))

def twistedZetaLeftRemainder (X B : ℝ) : ℂ :=
  twistedVerticalIntegralValue (twistedZetaVerticalIntegrand X B (1 / 4))

theorem twistedVerticalIntegral_budget_of_norm {q : ℕ} [NeZero q] {X B : ℝ}
    (hX : 0 < X) {f : ℝ → ℂ} (hf : AEStronglyMeasurable f)
    (hNorm : ∀ t : ℝ, ‖f t‖ ≤ (5 * X ^ (1 / 4 : ℝ)) *
      (paperUq q t * ‖paperTwistedMellin B ((1 / 4 : ℂ) + (t : ℂ) * I)‖)) :
    Integrable f ∧ ‖twistedVerticalIntegralValue f‖ ≤
      32 * X ^ (1 / 4 : ℝ) * Real.sqrt (1 + |B|) * mellinLogBudget q (7 * (1 + |B|)) := by
  have hActual := paperTwistedMellin_actual_vertical_budget (q := q)
    (sigma := 1 / 4) (by norm_num) (by norm_num) B
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hActual
  have hMajor := hActual.1.const_mul (5 * X ^ (1 / 4 : ℝ))
  refine ⟨hMajor.mono' hf (Filter.Eventually.of_forall hNorm), ?_⟩
  have hIntegral : ‖∫ t : ℝ, f t‖ ≤ (5 * X ^ (1 / 4 : ℝ)) *
      (∫ t : ℝ, paperUq q t * ‖paperTwistedMellin B ((1 / 4 : ℂ) + (t : ℂ) * I)‖) := by
    calc
      _ ≤ ∫ t : ℝ, (5 * X ^ (1 / 4 : ℝ)) *
          (paperUq q t * ‖paperTwistedMellin B ((1 / 4 : ℂ) + (t : ℂ) * I)‖) :=
        norm_integral_le_of_norm_le hMajor (Filter.Eventually.of_forall hNorm)
      _ = _ := integral_const_mul _ _
  have hScalar : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by simp
  rw [twistedVerticalIntegralValue, norm_mul, hScalar]
  calc
    _ ≤ (1 / (2 * Real.pi)) * ((5 * X ^ (1 / 4 : ℝ)) *
        (∫ t : ℝ, paperUq q t * ‖paperTwistedMellin B ((1 / 4 : ℂ) + (t : ℂ) * I)‖)) :=
      mul_le_mul_of_nonneg_left hIntegral (by positivity)
    _ = X ^ (1 / 4 : ℝ) * ((5 / (2 * Real.pi)) *
        (∫ t : ℝ, paperUq q t * ‖paperTwistedMellin B ((1 / 4 : ℂ) + (t : ℂ) * I)‖)) := by ring
    _ ≤ X ^ (1 / 4 : ℝ) *
        (32 * Real.sqrt (1 + |B|) * mellinLogBudget q (7 * (1 + |B|))) :=
      mul_le_mul_of_nonneg_left hActual.2 (Real.rpow_nonneg hX.le _)
    _ = _ := by ring

theorem twistedDirichletVerticalIntegrand_quarter_continuous {q : ℕ} [NeZero q]
    {X : ℝ} (hX : 0 < X) (grh : PrimitiveDirichletGRH)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    Continuous (twistedDirichletVerticalIntegrand χ X B (1 / 4)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let s : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  have hsRe : 0 < s.re := by norm_num [s]
  have hL : DirichletCharacter.LFunction χ s ≠ 0 := by
    intro hz
    have hc := (paperCompletedL_zero_iff χ hsRe).2 hz
    have hRe := paperCompletedL_zero_re_eq_half grh hχ hPrimitive hc
    norm_num [s] at hRe
  have hAnalytic : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have hContour : ContinuousAt (twistedDirichletContourIntegrand χ X B) s :=
    (hAnalytic.deriv.div hAnalytic hL).continuousAt.neg.mul
      (scaledTwistedMellin_analyticAt hX B hsRe).continuousAt
  have hLine : Continuous (fun u : ℝ => (1 / 4 : ℂ) + (u : ℂ) * I) := by fun_prop
  change ContinuousAt (fun u : ℝ => twistedDirichletContourIntegrand χ X B
    (((1 / 4 : ℝ) : ℂ) + (u : ℂ) * I)) t
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  exact ContinuousAt.comp (f := fun u : ℝ => (1 / 4 : ℂ) + (u : ℂ) * I)
    (x := t) hContour hLine.continuousAt

theorem norm_twistedDirichletVerticalIntegrand_quarter_le {q : ℕ} [NeZero q]
    {X : ℝ} (hX : 0 < X) (grh : PrimitiveDirichletGRH)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B t : ℝ) :
    ‖twistedDirichletVerticalIntegrand χ X B (1 / 4) t‖ ≤
      (5 * X ^ (1 / 4 : ℝ)) *
        (paperUq q t * ‖paperTwistedMellin B ((1 / 4 : ℂ) + (t : ℂ) * I)‖) := by
  rw [twistedDirichletVerticalIntegrand, twistedDirichletContourIntegrand,
    norm_mul, norm_neg, norm_scaledTwistedMellin hX]
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hRe : ((1 / 4 : ℂ) + (t : ℂ) * I).re = 1 / 4 := by norm_num
  rw [hRe]
  calc
    _ ≤ (5 * paperUq q t) *
        (X ^ (1 / 4 : ℝ) * ‖paperTwistedMellin B ((1 / 4 : ℂ) + (t : ℂ) * I)‖) :=
      mul_le_mul_of_nonneg_right
        (norm_LFunction_logDeriv_quarter_le_five_Uq grh hχ hPrimitive t) (by positivity)
    _ = _ := by ring

theorem twistedDirichlet_quarter_integrable_and_budget {q : ℕ} [NeZero q]
    {X : ℝ} (hX : 0 < X) (grh : PrimitiveDirichletGRH)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    Integrable (twistedDirichletVerticalIntegrand χ X B (1 / 4)) ∧
      ‖twistedDirichletLeftRemainder χ X B‖ ≤
        32 * X ^ (1 / 4 : ℝ) * Real.sqrt (1 + |B|) * mellinLogBudget q (7 * (1 + |B|)) :=
  twistedVerticalIntegral_budget_of_norm hX
    (twistedDirichletVerticalIntegrand_quarter_continuous hX grh hχ hPrimitive B).aestronglyMeasurable
    (norm_twistedDirichletVerticalIntegrand_quarter_le hX grh hχ hPrimitive B)

theorem twistedZetaVerticalIntegrand_quarter_continuous {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) (B : ℝ) :
    Continuous (twistedZetaVerticalIntegrand X B (1 / 4)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let s : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  have hsRe : 0 < s.re := by norm_num [s]
  have hs1 : s ≠ 1 := by intro h; have hr := congrArg Complex.re h; norm_num [s] at hr
  have hZeta : riemannZeta s ≠ 0 := by
    intro h
    have hZero := (paperZetaCompletion_zero_iff hsRe (by norm_num [s])).mpr h
    have hRe := paperZetaCompletion_zero_re_eq_half grh hZero
    norm_num [s] at hRe
  have hAnalytic : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
  have hContour : ContinuousAt (twistedZetaContourIntegrand X B) s :=
    (hAnalytic.deriv.div hAnalytic hZeta).continuousAt.neg.mul
      (scaledTwistedMellin_analyticAt hX B hsRe).continuousAt
  have hLine : Continuous (fun u : ℝ => (1 / 4 : ℂ) + (u : ℂ) * I) := by fun_prop
  change ContinuousAt (fun u : ℝ => twistedZetaContourIntegrand X B
    (((1 / 4 : ℝ) : ℂ) + (u : ℂ) * I)) t
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  exact ContinuousAt.comp (f := fun u : ℝ => (1 / 4 : ℂ) + (u : ℂ) * I)
    (x := t) hContour hLine.continuousAt

theorem norm_twistedZetaVerticalIntegrand_quarter_le {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) (B t : ℝ) :
    ‖twistedZetaVerticalIntegrand X B (1 / 4) t‖ ≤
      (5 * X ^ (1 / 4 : ℝ)) *
        (paperUq 1 t * ‖paperTwistedMellin B ((1 / 4 : ℂ) + (t : ℂ) * I)‖) := by
  rw [twistedZetaVerticalIntegrand, twistedZetaContourIntegrand,
    norm_mul, norm_neg, norm_scaledTwistedMellin hX]
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hRe : ((1 / 4 : ℂ) + (t : ℂ) * I).re = 1 / 4 := by norm_num
  rw [hRe]
  calc
    _ ≤ (5 * paperUq 1 t) *
        (X ^ (1 / 4 : ℝ) * ‖paperTwistedMellin B ((1 / 4 : ℂ) + (t : ℂ) * I)‖) :=
      mul_le_mul_of_nonneg_right (by
        simpa only [paperUq, Nat.cast_one, one_mul] using
          norm_riemannZeta_logDeriv_quarter_le_five_U grh t) (by positivity)
    _ = _ := by ring

theorem twistedZeta_quarter_integrable_and_budget {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) (B : ℝ) :
    Integrable (twistedZetaVerticalIntegrand X B (1 / 4)) ∧
      ‖twistedZetaLeftRemainder X B‖ ≤
        32 * X ^ (1 / 4 : ℝ) * Real.sqrt (1 + |B|) * mellinLogBudget 1 (7 * (1 + |B|)) :=
  twistedVerticalIntegral_budget_of_norm hX
    (twistedZetaVerticalIntegrand_quarter_continuous hX grh B).aestronglyMeasurable
    (norm_twistedZetaVerticalIntegrand_quarter_le hX grh B)

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.twistedDirichlet_quarter_integrable_and_budget
#print axioms GoldbachAudit.PaperA.twistedDirichlet_quarter_integrable_and_budget
#check GoldbachAudit.PaperA.twistedZeta_quarter_integrable_and_budget
#print axioms GoldbachAudit.PaperA.twistedZeta_quarter_integrable_and_budget
