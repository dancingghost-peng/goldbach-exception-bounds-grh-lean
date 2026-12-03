import PaperATwistedMellinDecay
import PaperATwistedContourBase
import PaperADirichletEulerBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The weighted Perron identity for the actual twisted Paper A weight, at
every positive real X.  The summation/integration interchange is justified
by an actual summable integral-norm majorant on Re s = 2.
-/

noncomputable section

open Complex MeasureTheory ArithmeticFunction
open scoped BigOperators LSeries.notation

set_option autoImplicit false

namespace GoldbachAudit.PaperA

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℝ)

def twistedDirichletPerronTerm (X : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (↗χ * ↗Λ) ((2 : ℂ) + (t : ℂ) * I) n *
    (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
      paperTwistedMellin B ((2 : ℂ) + (t : ℂ) * I)

omit [NeZero q] in
theorem twistedDirichletPerronTerm_norm {X : ℝ} (hX : 0 < X) (n : ℕ) (t : ℝ) :
    ‖twistedDirichletPerronTerm χ B X n t‖ =
      ‖LSeries.term (↗χ * ↗Λ) (2 : ℂ) n‖ * X ^ 2 *
        ‖paperTwistedMellin B ((2 : ℂ) + (t : ℂ) * I)‖ := by
  have hN : ‖LSeries.term (↗χ * ↗Λ) ((2 : ℂ) + (t : ℂ) * I) n‖ =
      ‖LSeries.term (↗χ * ↗Λ) (2 : ℂ) n‖ := by
    simp only [LSeries.norm_term_eq]
    norm_num
  have hPow : ‖(X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)‖ = X ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
    norm_num
  simp only [twistedDirichletPerronTerm, norm_mul, hN, hPow]

omit [NeZero q] in
theorem twistedDirichletPerronTerm_continuous {X : ℝ} (hX : 0 < X) (n : ℕ) :
    Continuous (twistedDirichletPerronTerm χ B X n) := by
  by_cases hn : n = 0
  · subst n
    change Continuous (fun t : ℝ => twistedDirichletPerronTerm χ B X 0 t)
    simp only [twistedDirichletPerronTerm, LSeries.term_zero, zero_mul]
    exact continuous_const
  have hLine : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) := by fun_prop
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hPowN := (continuous_const_cpow' hN).comp hLine
  have hPowX := (continuous_const_cpow' hXne).comp hLine
  have hTerm : Continuous (fun t : ℝ =>
      LSeries.term (↗χ * ↗Λ) ((2 : ℂ) + (t : ℂ) * I) n) := by
    simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div hPowN (fun t => Complex.cpow_ne_zero_iff.mpr (.inl hN))
  exact (hTerm.mul hPowX).mul (paperTwistedMellin_vertical_continuous B 2 (by norm_num))

omit [NeZero q] in
theorem twistedDirichletPerronTerm_integrable {X : ℝ} (hX : 0 < X) (n : ℕ) :
    Integrable (twistedDirichletPerronTerm χ B X n) := by
  apply (((paperTwistedMellin_verticalIntegrable_two B).norm.const_mul
    (‖LSeries.term (↗χ * ↗Λ) (2 : ℂ) n‖ * X ^ 2))).mono'
      (twistedDirichletPerronTerm_continuous χ B hX n).aestronglyMeasurable
  filter_upwards with t
  rw [twistedDirichletPerronTerm_norm χ B hX]
  rfl

omit [NeZero q] in
theorem twistedDirichletPerronTerm_integral_norm_summable {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ => ∫ t : ℝ, ‖twistedDirichletPerronTerm χ B X n t‖) := by
  have hSeries : Summable (fun n : ℕ =>
      ‖LSeries.term (↗χ * ↗Λ) (2 : ℂ) n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := (2 : ℂ)) (by norm_num)).norm
  have hIntegral (n : ℕ) : (∫ t : ℝ, ‖twistedDirichletPerronTerm χ B X n t‖) =
      ‖LSeries.term (↗χ * ↗Λ) (2 : ℂ) n‖ *
        (X ^ 2 * (∫ t : ℝ, ‖paperTwistedMellin B ((2 : ℂ) + (t : ℂ) * I)‖)) := by
    simp_rw [twistedDirichletPerronTerm_norm χ B hX]
    rw [integral_const_mul]
    ring
  simpa only [hIntegral] using hSeries.mul_right
    (X ^ 2 * (∫ t : ℝ, ‖paperTwistedMellin B ((2 : ℂ) + (t : ℂ) * I)‖))

omit [NeZero q] in
theorem twistedDirichletPerronTerm_integral {X : ℝ} (hX : 0 < X) (n : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, twistedDirichletPerronTerm χ B X n t) =
      ((↗χ * ↗Λ) n) * paperTwistedWeight B ((n : ℝ) / X) := by
  by_cases hn : n = 0
  · subst n
    simp [twistedDirichletPerronTerm]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hArgument : 0 < (n : ℝ) / X := div_pos hnR hX
  have hPowers (s : ℂ) : (n : ℂ) ^ (-s) * (X : ℂ) ^ s =
      (((n : ℝ) / X : ℝ) : ℂ) ^ (-s) := by
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hnR.le hX.le]
    simp only [Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv, inv_inv]
  have hPointwise (t : ℝ) : twistedDirichletPerronTerm χ B X n t = ((↗χ * ↗Λ) n) *
      ((((n : ℝ) / X : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
        paperTwistedMellin B ((2 : ℂ) + (t : ℂ) * I)) := by
    rw [twistedDirichletPerronTerm, LSeries.term_of_ne_zero hn, div_eq_mul_inv,
      ← Complex.cpow_neg]
    rw [mul_assoc ((↗χ * ↗Λ) n), hPowers]
    ring
  have hInverse := paperTwistedWeight_mellin_inversion B hArgument
  change (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
    ((((n : ℝ) / X : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))) *
      paperTwistedMellin B ((2 : ℂ) + (t : ℂ) * I)) =
        paperTwistedWeight B ((n : ℝ) / X) at hInverse
  calc
    _ = ((↗χ * ↗Λ) n) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        ((((n : ℝ) / X : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))) *
          paperTwistedMellin B ((2 : ℂ) + (t : ℂ) * I)) := by
      simp_rw [hPointwise]
      rw [integral_const_mul]
      push_cast
      ring
    _ = _ := by rw [hInverse]

/-- The actual weighted Perron identity, including absolute integral-norm
summability for its interchange. No GRH or explicit-formula input is used. -/
theorem paperTwistedWeight_dirichlet_perron {X : ℝ} (hX : 0 < X) :
    HasSum (fun n : ℕ => ((↗χ * ↗Λ) n) * paperTwistedWeight B ((n : ℝ) / X))
      ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        (-logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)) *
          (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
            paperTwistedMellin B ((2 : ℂ) + (t : ℂ) * I)) := by
  have h := (hasSum_integral_of_summable_integral_norm
    (twistedDirichletPerronTerm_integrable χ B hX) (twistedDirichletPerronTerm_integral_norm_summable χ B hX)).mul_left
      (1 / (2 * Real.pi) : ℂ)
  have hSum (t : ℝ) : (∑' n : ℕ, twistedDirichletPerronTerm χ B X n t) =
      (-logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)) *
        (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          paperTwistedMellin B ((2 : ℂ) + (t : ℂ) * I) := by
    simp only [twistedDirichletPerronTerm, tsum_mul_right]
    change LSeries (↗χ * ↗Λ) _ * _ * _ = _
    have hEuler : LSeries (↗χ * ↗Λ) ((2 : ℂ) + (t : ℂ) * I) =
        -logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I) := by
      rw [PaperADirichletFoundation.LFunction_logDeriv_eq_neg_twist_vonMangoldt χ (by norm_num)]
      simp
    rw [hEuler]
  simpa only [twistedDirichletPerronTerm_integral χ B hX, hSum] using h

theorem twistedDirichletVerticalIntegrand_right_continuous {X : ℝ} (hX : 0 < X) :
    Continuous (twistedDirichletVerticalIntegrand χ X B 2) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hRe : 1 < s.re := by norm_num [s]
  have hs1 : s ≠ 1 := by intro h; have hr := congrArg Complex.re h; norm_num [s] at hr
  have hDiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 1 < z.re} := by
    intro z hz
    have hz1 : z ≠ 1 := by intro h; subst z; norm_num at hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz1)).differentiableWithinAt
  have hA : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
    hDiff.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hRe)
  have hL : DirichletCharacter.LFunction χ s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) hRe.le
  have hContour : ContinuousAt (twistedDirichletContourIntegrand χ X B) s :=
    (hA.deriv.div hA hL).continuousAt.neg.mul
      (scaledTwistedMellin_analyticAt hX B (by linarith : 0 < s.re)).continuousAt
  exact ContinuousAt.comp (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * I)
    (x := t) hContour (by fun_prop)

theorem twistedDirichletVerticalIntegrand_right_integrable {X : ℝ} (hX : 0 < X) :
    Integrable (twistedDirichletVerticalIntegrand χ X B 2) := by
  apply (integrable_inv_one_add_sq.const_mul (2 * X ^ 2 * paperTwistedMellinDecayConstant B)).mono'
    (twistedDirichletVerticalIntegrand_right_continuous χ B hX).aestronglyMeasurable
  filter_upwards with t
  have hL := PaperADirichletFoundation.norm_LFunction_logDeriv_le_two χ
    (s := (2 : ℂ) + (t : ℂ) * I) (by norm_num)
  have hM := norm_paperTwistedMellin_rightLine_le B t
  have hPower : ‖(X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)‖ = X ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
    norm_num
  simp only [twistedDirichletVerticalIntegrand, twistedDirichletContourIntegrand,
    scaledTwistedMellin, norm_mul, norm_neg, Complex.ofReal_ofNat, hPower]
  calc
    _ ≤ 2 * (X ^ 2 * (paperTwistedMellinDecayConstant B / (1 + t ^ 2))) :=
      mul_le_mul hL (mul_le_mul_of_nonneg_left hM (sq_nonneg X)) (by positivity) (by norm_num)
    _ = _ := by ring

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperTwistedWeight_dirichlet_perron
#print axioms GoldbachAudit.PaperA.paperTwistedWeight_dirichlet_perron
#check GoldbachAudit.PaperA.twistedDirichletVerticalIntegrand_right_integrable
#print axioms GoldbachAudit.PaperA.twistedDirichletVerticalIntegrand_right_integrable

