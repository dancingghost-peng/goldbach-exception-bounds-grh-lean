import PaperALocalGRH
import PaperALocalDirichletKernel
import PaperALocalZetaKernel
import PaperATwistedMellinBounds
import PaperATwistedZeroBounds
import PaperATwistedVerticalBounds

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open Complex Complex.Hadamard MeasureTheory Set Filter Finset ArithmeticFunction
open PaperADirichletFoundation PaperAZetaFoundation
open scoped Topology BigOperators

namespace GoldbachAudit.PaperA

open MeasureTheory Complex Complex.Hadamard
open scoped FourierTransform
open PaperADirichletFoundation

theorem paperTwistedMellin_nonprincipal_zero_sum_le44_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    Summable (fun p : PaperZeroIndex χ => ‖paperTwistedMellin B (dirichletZeroPoint χ p)‖) ∧
      (∑' p : PaperZeroIndex χ, ‖paperTwistedMellin B (dirichletZeroPoint χ p)‖) ≤
        44 * Real.sqrt (1 + |B|) * mellinLogBudget q (7 * (1 + |B|)) := by
  have hw := paperTwistedMellin_actual_weighted_sampling_integral (q := q)
    (sigma := 1 / 2) (by norm_num) (by norm_num) B
  have hs := PaperAFTCSampling.paperZeroSampling_le_local grh hχ hPrimitive
    (paperTwistedMellin_actual_vertical_contDiff (sigma := 1 / 2) (by norm_num) (by norm_num) B) hw.1
  have hPoint (p : PaperZeroIndex χ) : dirichletZeroPoint χ p =
      ((1 / 2 : ℝ) : ℂ) + ((divisorZeroIndex₀_val p).im : ℂ) * I := by
    apply Complex.ext
    · have h := paperCompletedL_zero_re_eq_half_local grh hχ hPrimitive (paperCompletedL_index_eq_zero hχ p)
      simpa only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
        mul_zero, sub_zero, zero_mul, add_zero] using h
    · simp [dirichletZeroPoint]
  simp_rw [hPoint]
  exact ⟨hs.1, hs.2.trans hw.2⟩

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory Complex Complex.Hadamard
open scoped FourierTransform
open PaperADirichletFoundation

theorem paperTwistedMellin_zeta_zero_sum_le44_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (B : ℝ) :
    Summable (fun p : PaperAZetaFoundation.PaperZetaZeroIndex =>
      ‖paperTwistedMellin B (divisorZeroIndex₀_val p + 2)‖) ∧
      (∑' p : PaperAZetaFoundation.PaperZetaZeroIndex,
        ‖paperTwistedMellin B (divisorZeroIndex₀_val p + 2)‖) ≤
        44 * Real.sqrt (1 + |B|) * mellinLogBudget 1 (7 * (1 + |B|)) := by
  have hw := paperTwistedMellin_actual_weighted_sampling_integral (q := 1)
    (sigma := 1 / 2) (by norm_num) (by norm_num) B
  have hs := PaperAZetaFoundation.paperZetaZeroSampling_le_local grh
    (paperTwistedMellin_actual_vertical_contDiff (sigma := 1 / 2) (by norm_num) (by norm_num) B) hw.1
  have hPoint (p : PaperAZetaFoundation.PaperZetaZeroIndex) : divisorZeroIndex₀_val p + 2 =
      ((1 / 2 : ℝ) : ℂ) + ((divisorZeroIndex₀_val p).im : ℂ) * I := by
    apply Complex.ext
    · have h := PaperAZetaFoundation.paperZetaCompletion_zero_re_eq_half_local grh
        (PaperAZetaFoundation.paperZetaCompletion_index_eq_zero p)
      simpa only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
        mul_zero, sub_zero, zero_mul, add_zero] using h
    · simp
  simp_rw [hPoint]
  exact ⟨hs.1, hs.2.trans hw.2⟩

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory Complex Complex.Hadamard
open PaperADirichletFoundation

theorem scaledTwistedMellin_nonprincipal_zero_norm_bound_local {q : ℕ} [NeZero q]
    {X : ℝ} (hX : 0 < X) (grh : (GoldbachAudit.PaperA.ModulusGRH q))
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    Summable (fun p : PaperZeroIndex χ => ‖scaledTwistedMellin X B (dirichletZeroPoint χ p)‖) ∧
      (∑' p : PaperZeroIndex χ, ‖scaledTwistedMellin X B (dirichletZeroPoint χ p)‖) ≤
        44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget q (7 * (1 + |B|)) := by
  have hRaw := paperTwistedMellin_nonprincipal_zero_sum_le44_local grh hχ hPrimitive B
  exact scaledTwistedMellin_zero_bound_of_raw hX (dirichletZeroPoint χ)
    (fun p => paperCompletedL_zero_re_eq_half_local grh hχ hPrimitive (paperCompletedL_index_eq_zero hχ p))
    hRaw.1 hRaw.2

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory Complex Complex.Hadamard
open PaperADirichletFoundation

theorem norm_scaledTwistedMellin_nonprincipal_zero_tsum_le_local {q : ℕ} [NeZero q]
    {X : ℝ} (hX : 0 < X) (grh : (GoldbachAudit.PaperA.ModulusGRH q))
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    ‖∑' p : PaperZeroIndex χ, scaledTwistedMellin X B (dirichletZeroPoint χ p)‖ ≤
      44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget q (7 * (1 + |B|)) := by
  have h := scaledTwistedMellin_nonprincipal_zero_norm_bound_local hX grh hχ hPrimitive B
  exact (norm_tsum_le_tsum_norm h.1).trans h.2

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory Complex Complex.Hadamard
open PaperADirichletFoundation

theorem scaledTwistedMellin_zeta_zero_norm_bound_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (B : ℝ) :
    Summable (fun p : PaperAZetaFoundation.PaperZetaZeroIndex =>
      ‖scaledTwistedMellin X B (divisorZeroIndex₀_val p + 2)‖) ∧
      (∑' p : PaperAZetaFoundation.PaperZetaZeroIndex,
        ‖scaledTwistedMellin X B (divisorZeroIndex₀_val p + 2)‖) ≤
        44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget 1 (7 * (1 + |B|)) := by
  have hRaw := paperTwistedMellin_zeta_zero_sum_le44_local grh B
  exact scaledTwistedMellin_zero_bound_of_raw hX (fun p => divisorZeroIndex₀_val p + 2)
    (fun p => PaperAZetaFoundation.paperZetaCompletion_zero_re_eq_half_local grh
      (PaperAZetaFoundation.paperZetaCompletion_index_eq_zero p)) hRaw.1 hRaw.2

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory Complex Complex.Hadamard
open PaperADirichletFoundation

theorem norm_scaledTwistedMellin_zeta_zero_tsum_le_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (B : ℝ) :
    ‖∑' p : PaperAZetaFoundation.PaperZetaZeroIndex,
      scaledTwistedMellin X B (divisorZeroIndex₀_val p + 2)‖ ≤
        44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget 1 (7 * (1 + |B|)) := by
  have h := scaledTwistedMellin_zeta_zero_norm_bound_local hX grh B
  exact (norm_tsum_le_tsum_norm h.1).trans h.2

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory Complex
open PaperADirichletFoundation PaperAZetaFoundation

theorem twistedDirichletVerticalIntegrand_quarter_continuous_local {q : ℕ} [NeZero q]
    {X : ℝ} (hX : 0 < X) (grh : (GoldbachAudit.PaperA.ModulusGRH q))
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    Continuous (twistedDirichletVerticalIntegrand χ X B (1 / 4)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let s : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  have hsRe : 0 < s.re := by norm_num [s]
  have hL : DirichletCharacter.LFunction χ s ≠ 0 := by
    intro hz
    have hc := (paperCompletedL_zero_iff χ hsRe).2 hz
    have hRe := paperCompletedL_zero_re_eq_half_local grh hχ hPrimitive hc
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

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory Complex
open PaperADirichletFoundation PaperAZetaFoundation

theorem norm_twistedDirichletVerticalIntegrand_quarter_le_local {q : ℕ} [NeZero q]
    {X : ℝ} (hX : 0 < X) (grh : (GoldbachAudit.PaperA.ModulusGRH q))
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
        (norm_LFunction_logDeriv_quarter_le_five_Uq_local grh hχ hPrimitive t) (by positivity)
    _ = _ := by ring

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory Complex
open PaperADirichletFoundation PaperAZetaFoundation

theorem twistedDirichlet_quarter_integrable_and_budget_local {q : ℕ} [NeZero q]
    {X : ℝ} (hX : 0 < X) (grh : (GoldbachAudit.PaperA.ModulusGRH q))
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    Integrable (twistedDirichletVerticalIntegrand χ X B (1 / 4)) ∧
      ‖twistedDirichletLeftRemainder χ X B‖ ≤
        32 * X ^ (1 / 4 : ℝ) * Real.sqrt (1 + |B|) * mellinLogBudget q (7 * (1 + |B|)) :=
  twistedVerticalIntegral_budget_of_norm hX
    (twistedDirichletVerticalIntegrand_quarter_continuous_local hX grh hχ hPrimitive B).aestronglyMeasurable
    (norm_twistedDirichletVerticalIntegrand_quarter_le_local hX grh hχ hPrimitive B)

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory Complex
open PaperADirichletFoundation PaperAZetaFoundation

theorem twistedZetaVerticalIntegrand_quarter_continuous_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (B : ℝ) :
    Continuous (twistedZetaVerticalIntegrand X B (1 / 4)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let s : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  have hsRe : 0 < s.re := by norm_num [s]
  have hs1 : s ≠ 1 := by intro h; have hr := congrArg Complex.re h; norm_num [s] at hr
  have hZeta : riemannZeta s ≠ 0 := by
    intro h
    have hZero := (paperZetaCompletion_zero_iff hsRe (by norm_num [s])).mpr h
    have hRe := paperZetaCompletion_zero_re_eq_half_local grh hZero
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

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory Complex
open PaperADirichletFoundation PaperAZetaFoundation

theorem norm_twistedZetaVerticalIntegrand_quarter_le_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (B t : ℝ) :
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
          norm_riemannZeta_logDeriv_quarter_le_five_U_local grh t) (by positivity)
    _ = _ := by ring

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory Complex
open PaperADirichletFoundation PaperAZetaFoundation

theorem twistedZeta_quarter_integrable_and_budget_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (B : ℝ) :
    Integrable (twistedZetaVerticalIntegrand X B (1 / 4)) ∧
      ‖twistedZetaLeftRemainder X B‖ ≤
        32 * X ^ (1 / 4 : ℝ) * Real.sqrt (1 + |B|) * mellinLogBudget 1 (7 * (1 + |B|)) :=
  twistedVerticalIntegral_budget_of_norm hX
    (twistedZetaVerticalIntegrand_quarter_continuous_local hX grh B).aestronglyMeasurable
    (norm_twistedZetaVerticalIntegrand_quarter_le_local hX grh B)

end GoldbachAudit.PaperA
