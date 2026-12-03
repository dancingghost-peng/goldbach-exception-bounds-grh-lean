import PaperASquaredContour
import PaperALogIntegral

/-! The actual shifted vertical integral, its absolute integrability and numerical 3000 budget. -/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation

namespace GoldbachAudit.PaperA

def squaredLeftIntegrand (X t : ℝ) : ℂ :=
  squaredContourIntegrand X ((1 / 4 : ℂ) + (t : ℂ) * I)

theorem norm_squaredLeftIntegrand_le {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) (t : ℝ) :
    ‖squaredLeftIntegrand X t‖ ≤
      (400 * X ^ (1 / 4 : ℝ)) * ((10 + Real.log (4 + |t|)) / (1 + t ^ 2)) := by
  let s : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  let U : ℝ := 10 + Real.log (4 + |t|)
  have hU : 0 ≤ U := by
    have hLog : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    dsimp [U]
    linarith
  have hL : ‖logDeriv riemannZeta s‖ ≤ 5 * U := norm_riemannZeta_logDeriv_quarter_le_five_U grh t
  have hH : ‖scaledSquaredMellin X s‖ ≤ X ^ (1 / 4 : ℝ) * (80 / (1 + t ^ 2)) := by
    rw [scaledSquaredMellin, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]
    have hRe : s.re = 1 / 4 := by norm_num [s]
    rw [hRe]
    exact mul_le_mul_of_nonneg_left (norm_paperSquaredMellin_quarterLine_le t)
      (Real.rpow_nonneg hX.le _)
  change ‖-(logDeriv riemannZeta s) * scaledSquaredMellin X s‖ ≤ _
  rw [norm_mul, norm_neg]
  calc
    _ ≤ (5 * U) * ‖scaledSquaredMellin X s‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ ≤ (5 * U) * (X ^ (1 / 4 : ℝ) * (80 / (1 + t ^ 2))) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by dsimp [U]; ring

theorem squaredLeftIntegrand_continuous {X : ℝ} (hX : 0 < X) (grh : PrimitiveDirichletGRH) :
    Continuous (squaredLeftIntegrand X) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let s : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  have hs0 : 0 < s.re := by norm_num [s]
  have hs1 : s ≠ 1 := by intro h; have hr := congrArg Complex.re h; norm_num [s] at hr
  have hZeta : riemannZeta s ≠ 0 := by
    intro h
    have hZero := (paperZetaCompletion_zero_iff hs0 (by norm_num [s])).mpr h
    have hRe := paperZetaCompletion_zero_re_eq_half grh hZero
    norm_num [s] at hRe
  have hZetaAnalytic : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
  have hContour : ContinuousAt (squaredContourIntegrand X) s :=
    (hZetaAnalytic.deriv.div hZetaAnalytic hZeta).continuousAt.neg.mul
      (scaledSquaredMellin_analyticAt hX hs0).continuousAt
  have hLine : Continuous (fun u : ℝ => (1 / 4 : ℂ) + (u : ℂ) * I) := by fun_prop
  exact ContinuousAt.comp (f := fun u : ℝ => (1 / 4 : ℂ) + (u : ℂ) * I)
    (x := t) hContour hLine.continuousAt

theorem squaredLeftIntegrand_integrable {X : ℝ} (hX : 0 < X) (grh : PrimitiveDirichletGRH) :
    Integrable (squaredLeftIntegrand X) := by
  have hMajor := PaperALogIntegral.logarithmic_integrable.const_mul (400 * X ^ (1 / 4 : ℝ))
  exact hMajor.mono' (squaredLeftIntegrand_continuous hX grh).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_squaredLeftIntegrand_le hX grh))

def squaredLeftRemainder (X : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, squaredLeftIntegrand X t

theorem norm_squaredLeftRemainder_le {X : ℝ} (hX : 0 < X) (grh : PrimitiveDirichletGRH) :
    ‖squaredLeftRemainder X‖ ≤ 3000 * X ^ (1 / 4 : ℝ) := by
  have hScalar : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    simp
  have hMajor := PaperALogIntegral.logarithmic_integrable.const_mul (400 * X ^ (1 / 4 : ℝ))
  have hIntegral : ‖∫ t : ℝ, squaredLeftIntegrand X t‖ ≤
      (400 * X ^ (1 / 4 : ℝ)) * 44 := by
    calc
      _ ≤ ∫ t : ℝ, (400 * X ^ (1 / 4 : ℝ)) *
          ((10 + Real.log (4 + |t|)) / (1 + t ^ 2)) :=
        MeasureTheory.norm_integral_le_of_norm_le hMajor
          (Filter.Eventually.of_forall (norm_squaredLeftIntegrand_le hX grh))
      _ = (400 * X ^ (1 / 4 : ℝ)) *
          ∫ t : ℝ, (10 + Real.log (4 + |t|)) / (1 + t ^ 2) := integral_const_mul _ _
      _ ≤ (400 * X ^ (1 / 4 : ℝ)) * 44 := mul_le_mul_of_nonneg_left
        PaperALogIntegral.logarithmic_integral_le_forty_four (by positivity)
  have hCoeff : (17600 : ℝ) / (2 * Real.pi) ≤ 3000 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    nlinarith [Real.pi_gt_d2]
  rw [squaredLeftRemainder, norm_mul, hScalar]
  calc
    _ ≤ (1 / (2 * Real.pi)) * ((400 * X ^ (1 / 4 : ℝ)) * 44) :=
      mul_le_mul_of_nonneg_left hIntegral (by positivity)
    _ = ((17600 : ℝ) / (2 * Real.pi)) * X ^ (1 / 4 : ℝ) := by ring
    _ ≤ 3000 * X ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hX.le _)

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.norm_squaredLeftIntegrand_le
#print axioms GoldbachAudit.PaperA.norm_squaredLeftIntegrand_le
#check GoldbachAudit.PaperA.squaredLeftIntegrand_continuous
#print axioms GoldbachAudit.PaperA.squaredLeftIntegrand_continuous
#check GoldbachAudit.PaperA.squaredLeftIntegrand_integrable
#print axioms GoldbachAudit.PaperA.squaredLeftIntegrand_integrable
#check GoldbachAudit.PaperA.norm_squaredLeftRemainder_le
#print axioms GoldbachAudit.PaperA.norm_squaredLeftRemainder_le

