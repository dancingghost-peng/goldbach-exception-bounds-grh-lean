import PaperALocalGRH
import PaperALocalZetaKernel
import PaperASquaredContour
import PaperASquaredMellin
import PaperASquaredVerticalBudget
import PaperASquaredZeroSum
import PaperASquaredInfiniteContour
import PaperASquaredHorizontalDecay
import PaperASquaredWeightFormula
import PaperAActualEnergy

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

theorem boundedZetaZeroIndices_finite_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (T : ℝ) :
    (boundedZetaZeroIndices T).Finite := by
  have hFinite := divisorZeroIndex₀_norm_le_finite
    (f := fun w : ℂ => paperZetaCompletion (w + 2)) (U := univ) (T + 2) (by simp)
  apply hFinite.subset
  intro p hp
  have hHeight : |(divisorZeroIndex₀_val p).im| < T := by
    simpa [boundedZetaZeroIndices, zetaZeroPoint] using hp
  have hRe := paperZetaCompletion_zero_re_eq_half_local grh (paperZetaCompletion_index_eq_zero p)
  have hValRe : (divisorZeroIndex₀_val p).re = -3 / 2 := by
    norm_num at hRe
    linarith
  have hNorm := Complex.norm_le_abs_re_add_abs_im (divisorZeroIndex₀_val p)
  rw [hValRe] at hNorm
  norm_num at hNorm
  change ‖divisorZeroIndex₀_val p‖ ≤ T + 2
  linarith

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue

def zetaHeightPoints_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (T : ℝ) : Finset ℂ :=
  ((boundedZetaZeroIndices_finite_local grh T).toFinset).image zetaZeroPoint

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue

theorem mem_zetaHeightPoints_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (T : ℝ) (rho : ℂ) :
    rho ∈ zetaHeightPoints_local grh T ↔ paperZetaCompletion rho = 0 ∧ |rho.im| < T := by
  classical
  constructor
  · intro h
    obtain ⟨p, hp, hpEq⟩ := Finset.mem_image.mp h
    have hHeight : |(zetaZeroPoint p).im| < T :=
      (boundedZetaZeroIndices_finite_local grh T).mem_toFinset.mp hp
    rw [hpEq] at hHeight
    refine ⟨?_, hHeight⟩
    rw [← hpEq]
    exact paperZetaCompletion_index_eq_zero p
  · rintro ⟨hZero, hHeight⟩
    obtain ⟨p, hp⟩ := paperZetaCompletion_zero_has_index hZero
    apply Finset.mem_image.mpr
    refine ⟨p, ?_, hp⟩
    apply (boundedZetaZeroIndices_finite_local grh T).mem_toFinset.mpr
    change |(divisorZeroIndex₀_val p + 2).im| < T
    rw [hp]
    exact hHeight

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue

theorem one_not_mem_zetaHeightPoints_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (T : ℝ) :
    (1 : ℂ) ∉ zetaHeightPoints_local grh T := by
  intro h
  have hZero := ((mem_zetaHeightPoints_local grh T 1).mp h).1
  rw [paperZetaCompletion_one] at hZero
  norm_num at hZero

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue

def squaredPoleFinset_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (T : ℝ) : Finset ℂ :=
  insert 1 (zetaHeightPoints_local grh T)

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue

theorem sum_squaredPoleResidue_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (T X : ℝ) :
    (∑ rho ∈ squaredPoleFinset_local grh T, squaredPoleResidue X rho) =
      (13 / 6 : ℂ) * X - ∑ rho ∈ zetaHeightPoints_local grh T,
        (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho := by
  classical
  rw [squaredPoleFinset_local, Finset.sum_insert (one_not_mem_zetaHeightPoints_local grh T)]
  have hSum : (∑ rho ∈ zetaHeightPoints_local grh T, squaredPoleResidue X rho) =
      -(∑ rho ∈ zetaHeightPoints_local grh T,
        (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro rho hp
    have hp1 : rho ≠ 1 := by intro h; exact one_not_mem_zetaHeightPoints_local grh T (h ▸ hp)
    simp only [squaredPoleResidue, ite_eq_right hp1]
  have hOne : squaredPoleResidue X 1 = (13 / 6 : ℂ) * X := by simp [squaredPoleResidue]
  rw [hSum, hOne]
  ring

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue

theorem squaredContour_truncated_residue_local {X T : ℝ} (hX : 0 < X) (hT : 0 < T)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1))
    (hAvoid : ∀ rho : ℂ, paperZetaCompletion rho = 0 → |rho.im| ≠ T) :
    realBoundary (squaredContourIntegrand X) (1 / 4) 2 (-T) T =
      ((2 * Real.pi : ℂ) * I) * ((13 / 6 : ℂ) * X -
        ∑ rho ∈ zetaHeightPoints_local grh T,
          (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho) := by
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
        ∀ᶠ z in 𝓝[≠] p, squaredContourIntegrand X z = squaredPoleResidue X p / (z - p) + g z := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hp | hp
    · subst p
      simpa [squaredContourIntegrand, squaredPoleResidue] using
        squaredMellin_zeta_pole_principal_part hX
    · have hInfo := (mem_zetaHeightPoints_local grh T p).mp hp
      have hp1 : p ≠ 1 := by intro h; exact one_not_mem_zetaHeightPoints_local grh T (h ▸ hp)
      simpa only [squaredContourIntegrand, squaredPoleResidue, ite_eq_right hp1] using
        squaredMellin_zeta_zero_principal_part hX hInfo.1
  have hAway : ∀ z ∈ uIcc (1 / 4 : ℝ) 2 ×ℂ uIcc (-T) T,
      z ∉ squaredPoleFinset_local grh T → AnalyticAt ℂ (squaredContourIntegrand X) z := by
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
      (scaledSquaredMellin_analyticAt hX (by linarith [hRect.1.1]))
  have h := realBoundary_finite_residue (squaredPoleFinset_local grh T) (squaredPoleResidue X)
    (squaredContourIntegrand X) (1 / 4) 2 (-T) T hInside hAway hPrincipal
  rw [sum_squaredPoleResidue_local] at h
  exact h

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex MeasureTheory Set intervalIntegral

theorem paperSquaredMellin_zetaZero_norm_summable_and_le_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    Summable (fun p : Complex.Hadamard.divisorZeroIndex₀
        (fun w : ℂ => PaperAZetaFoundation.paperZetaCompletion (w + 2)) univ =>
      ‖paperSquaredMellin (Complex.Hadamard.divisorZeroIndex₀_val p + 2)‖) ∧
    (∑' p : Complex.Hadamard.divisorZeroIndex₀
        (fun w : ℂ => PaperAZetaFoundation.paperZetaCompletion (w + 2)) univ,
      ‖paperSquaredMellin (Complex.Hadamard.divisorZeroIndex₀_val p + 2)‖) ≤ 240 := by
  let g : ℂ → ℂ := fun w => PaperAZetaFoundation.paperZetaCompletion (w + 2)
  let rho : Complex.Hadamard.divisorZeroIndex₀ g univ → ℂ :=
    fun p => Complex.Hadamard.divisorZeroIndex₀_val p + 2
  have hg : Differentiable ℂ g :=
    PaperAZetaFoundation.paperZetaCompletion_differentiable.comp (by fun_prop)
  have hRho : ∀ p, (rho p).re = 1 / 2 := by
    intro p
    exact PaperAZetaFoundation.paperZetaCompletion_zero_re_eq_half_local grh
      (PaperADirichletFoundation.indexedZero_eq_zero hg p)
  let K : Complex.Hadamard.divisorZeroIndex₀ g univ → ℝ := fun p =>
    (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (Complex.Hadamard.divisorZeroIndex₀_val p).im ^ 2)
  have hKernel := PaperAZetaFoundation.paperZetaCompletion_zeroKernel_hasSum_local grh 0
  have hKernelSummable : Summable K := by
    simpa only [K, zero_sub, neg_sq] using hKernel.summable
  have hTerm : ∀ p, ‖paperSquaredMellin (rho p)‖ ≤ 40 * K p := by
    intro p
    have hEq : rho p = (1 / 2 : ℂ) + ((rho p).im : ℂ) * I := by
      apply Complex.ext <;> simp [hRho p]
    have h := norm_paperSquaredMellin_halfLine_le (rho p).im
    rw [← hEq] at h
    simpa [K, rho] using h
  have hMajor : Summable (fun p => 40 * K p) := hKernelSummable.mul_left 40
  have hNorm : Summable (fun p => ‖paperSquaredMellin (rho p)‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) hTerm hMajor
  refine ⟨hNorm, ?_⟩
  have hBudget : (∑' p, K p) ≤ (10 + Real.log 4) / 2 := by
    simpa only [K, zero_sub, neg_sq, abs_zero, add_zero] using
      PaperAZetaFoundation.paperZetaCompletion_zeroKernel_le_half_U_local grh 0
  have hLog : Real.log 4 ≤ 2 := by
    have hTwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hFour : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hFour]
    linarith
  calc
    _ ≤ ∑' p, 40 * K p := hNorm.tsum_le_tsum hTerm hMajor
    _ = 40 * ∑' p, K p := tsum_mul_left
    _ ≤ 40 * ((10 + Real.log 4) / 2) := mul_le_mul_of_nonneg_left hBudget (by norm_num)
    _ ≤ 240 := by linarith

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation

theorem norm_squaredLeftIntegrand_le_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (t : ℝ) :
    ‖squaredLeftIntegrand X t‖ ≤
      (400 * X ^ (1 / 4 : ℝ)) * ((10 + Real.log (4 + |t|)) / (1 + t ^ 2)) := by
  let s : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  let U : ℝ := 10 + Real.log (4 + |t|)
  have hU : 0 ≤ U := by
    have hLog : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    dsimp [U]
    linarith
  have hL : ‖logDeriv riemannZeta s‖ ≤ 5 * U := norm_riemannZeta_logDeriv_quarter_le_five_U_local grh t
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

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation

theorem squaredLeftIntegrand_continuous_local {X : ℝ} (hX : 0 < X) (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    Continuous (squaredLeftIntegrand X) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let s : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  have hs0 : 0 < s.re := by norm_num [s]
  have hs1 : s ≠ 1 := by intro h; have hr := congrArg Complex.re h; norm_num [s] at hr
  have hZeta : riemannZeta s ≠ 0 := by
    intro h
    have hZero := (paperZetaCompletion_zero_iff hs0 (by norm_num [s])).mpr h
    have hRe := paperZetaCompletion_zero_re_eq_half_local grh hZero
    norm_num [s] at hRe
  have hZetaAnalytic : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
  have hContour : ContinuousAt (squaredContourIntegrand X) s :=
    (hZetaAnalytic.deriv.div hZetaAnalytic hZeta).continuousAt.neg.mul
      (scaledSquaredMellin_analyticAt hX hs0).continuousAt
  have hLine : Continuous (fun u : ℝ => (1 / 4 : ℂ) + (u : ℂ) * I) := by fun_prop
  exact ContinuousAt.comp (f := fun u : ℝ => (1 / 4 : ℂ) + (u : ℂ) * I)
    (x := t) hContour hLine.continuousAt

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation

theorem squaredLeftIntegrand_integrable_local {X : ℝ} (hX : 0 < X) (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    Integrable (squaredLeftIntegrand X) := by
  have hMajor := PaperALogIntegral.logarithmic_integrable.const_mul (400 * X ^ (1 / 4 : ℝ))
  exact hMajor.mono' (squaredLeftIntegrand_continuous_local hX grh).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_squaredLeftIntegrand_le_local hX grh))

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation

theorem norm_squaredLeftRemainder_le_local {X : ℝ} (hX : 0 < X) (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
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
          (Filter.Eventually.of_forall (norm_squaredLeftIntegrand_le_local hX grh))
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

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition

def zetaHeightIndexFinset_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (T : ℝ) : Finset PaperZetaZeroIndex :=
  (boundedZetaZeroIndices_finite_local grh T).toFinset

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition

theorem zetaHeightFiber_eq_full_fiber_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (T : ℝ) {rho : ℂ}
    (hRho : rho ∈ zetaHeightPoints_local grh T) :
    (zetaHeightIndexFinset_local grh T).filter (fun p => zetaZeroPoint p = rho) =
      divisorZeroIndex₀_fiberFinset (fun w : ℂ => paperZetaCompletion (w + 2)) (rho - 2) := by
  classical
  ext p
  constructor
  · intro hp
    have hpEq := (Finset.mem_filter.mp hp).2
    apply (mem_divisorZeroIndex₀_fiberFinset _ _ p).mpr
    dsimp [zetaZeroPoint] at hpEq
    linear_combination hpEq
  · intro hp
    have hpVal := (mem_divisorZeroIndex₀_fiberFinset _ _ p).mp hp
    have hpEq : zetaZeroPoint p = rho := by dsimp [zetaZeroPoint]; rw [hpVal]; ring
    apply Finset.mem_filter.mpr
    refine ⟨?_, hpEq⟩
    apply (boundedZetaZeroIndices_finite_local grh T).mem_toFinset.mpr
    change |(zetaZeroPoint p).im| < T
    rw [hpEq]
    exact ((mem_zetaHeightPoints_local grh T rho).mp hRho).2

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition

theorem zetaHeightFiber_card_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (T : ℝ) {rho : ℂ}
    (hRho : rho ∈ zetaHeightPoints_local grh T) :
    ((zetaHeightIndexFinset_local grh T).filter (fun p => zetaZeroPoint p = rho)).card =
      analyticOrderNatAt paperZetaCompletion rho := by
  have hZero := ((mem_zetaHeightPoints_local grh T rho).mp hRho).1
  have hShiftNe : rho - 2 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith [(paperZetaCompletion_zero_in_strip hZero).2]
  have hg : Differentiable ℂ (fun w : ℂ => paperZetaCompletion (w + 2)) :=
    paperZetaCompletion_differentiable.comp (by fun_prop)
  rw [zetaHeightFiber_eq_full_fiber_local grh T hRho,
    divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hg hShiftNe,
    shiftedCompletion_order_at]

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition

theorem zetaHeightMultiplicitySum_eq_indexSum_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (T : ℝ) (H : ℂ → ℂ) :
    (∑ rho ∈ zetaHeightPoints_local grh T, (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho) =
      ∑ p ∈ zetaHeightIndexFinset_local grh T, H (zetaZeroPoint p) := by
  classical
  have hMap : ∀ p ∈ zetaHeightIndexFinset_local grh T, zetaZeroPoint p ∈ zetaHeightPoints_local grh T := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hFiber := Finset.sum_fiberwise_of_maps_to' hMap H
  calc
    _ = ∑ rho ∈ zetaHeightPoints_local grh T,
        ∑ p ∈ (zetaHeightIndexFinset_local grh T).filter (fun p => zetaZeroPoint p = rho), H rho := by
      apply Finset.sum_congr rfl
      intro rho hp
      rw [Finset.sum_const, nsmul_eq_mul, zetaHeightFiber_card_local grh T hp]
    _ = _ := hFiber

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition

theorem norm_scaledSquaredMellin_at_zero_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (p : PaperZetaZeroIndex) :
    ‖scaledSquaredMellin X (zetaZeroPoint p)‖ =
      Real.sqrt X * ‖paperSquaredMellin (zetaZeroPoint p)‖ := by
  have hRe := paperZetaCompletion_zero_re_eq_half_local grh (paperZetaCompletion_index_eq_zero p)
  rw [scaledSquaredMellin, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
    show (zetaZeroPoint p).re = 1 / 2 from hRe, ← Real.sqrt_eq_rpow]

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition

theorem scaledSquaredMellin_zero_norm_summable_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    Summable (fun p : PaperZetaZeroIndex => ‖scaledSquaredMellin X (zetaZeroPoint p)‖) := by
  have hF := (paperSquaredMellin_zetaZero_norm_summable_and_le_local grh).1
  have h := hF.mul_left (Real.sqrt X)
  exact h.congr (fun p => (norm_scaledSquaredMellin_at_zero_local hX grh p).symm)

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition

theorem scaledSquaredMellin_zero_summable_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    Summable (fun p : PaperZetaZeroIndex => scaledSquaredMellin X (zetaZeroPoint p)) :=
  summable_norm_iff.mp (scaledSquaredMellin_zero_norm_summable_local hX grh)

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition

theorem norm_scaledSquaredMellin_zero_tsum_le_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    ‖∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p)‖ ≤ 240 * Real.sqrt X := by
  calc
    _ ≤ ∑' p : PaperZetaZeroIndex, ‖scaledSquaredMellin X (zetaZeroPoint p)‖ :=
      norm_tsum_le_tsum_norm (scaledSquaredMellin_zero_norm_summable_local hX grh)
    _ = Real.sqrt X * ∑' p : PaperZetaZeroIndex, ‖paperSquaredMellin (zetaZeroPoint p)‖ := by
      simp_rw [norm_scaledSquaredMellin_at_zero_local hX grh]
      exact tsum_mul_left
    _ ≤ Real.sqrt X * 240 := mul_le_mul_of_nonneg_left
      (paperSquaredMellin_zetaZero_norm_summable_and_le_local grh).2 (Real.sqrt_nonneg _)
    _ = 240 * Real.sqrt X := by ring

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition

theorem zetaHeightIndexFinset_tendsto_atTop_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1))
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => zetaHeightIndexFinset_local grh (T n)) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  induction s using Finset.cons_induction with
  | empty => exact Filter.Eventually.of_forall (fun _ => Finset.empty_subset _)
  | cons p s hp ih =>
    filter_upwards [ih, hT.eventually (eventually_gt_atTop |(zetaZeroPoint p).im|)] with n hn hpHeight
    intro q hq
    rcases Finset.mem_cons.mp hq with hq | hq
    · subst q
      exact (boundedZetaZeroIndices_finite_local grh (T n)).mem_toFinset.mpr hpHeight
    · exact hn hq

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition

theorem zetaHeightMultiplicitySum_tendsto_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => ∑ rho ∈ zetaHeightPoints_local grh (T n),
      (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho)
      atTop (𝓝 (∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p))) := by
  have h := (scaledSquaredMellin_zero_summable_local hX grh).hasSum.comp
    (zetaHeightIndexFinset_tendsto_atTop_local grh hT)
  have hEq : (fun n => ∑ rho ∈ zetaHeightPoints_local grh (T n),
      (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho) =
      (fun n => ∑ p ∈ zetaHeightIndexFinset_local grh (T n), scaledSquaredMellin X (zetaZeroPoint p)) := by
    funext n
    exact zetaHeightMultiplicitySum_eq_indexSum_local grh (T n) (scaledSquaredMellin X)
  rw [hEq]
  exact h

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex MeasureTheory Set Filter ArithmeticFunction
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation PaperARectangleDecomposition

theorem squaredVerticalIntegrals_tendsto_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => ∫ t in -(T n)..T n, squaredRightIntegrand X t)
        atTop (𝓝 (∫ t : ℝ, squaredRightIntegrand X t)) ∧
      Tendsto (fun n => ∫ t in -(T n)..T n, squaredLeftIntegrand X t)
        atTop (𝓝 (∫ t : ℝ, squaredLeftIntegrand X t)) := by
  have hNeg : Tendsto (fun n => -(T n)) atTop atBot := tendsto_neg_atTop_atBot.comp hT
  exact ⟨intervalIntegral_tendsto_integral (squaredRightIntegrand_integrable hX) hNeg hT,
    intervalIntegral_tendsto_integral (squaredLeftIntegrand_integrable_local hX grh) hNeg hT⟩

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex MeasureTheory Set Filter ArithmeticFunction
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation PaperARectangleDecomposition

theorem squaredContour_infinite_of_horizontal_tendsto_local {X : ℝ} (hX : 0 < X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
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
  have hVert := squaredVerticalIntegrals_tendsto_local hX grh hT
  have hIconst : Tendsto (fun _ : ℕ => (I : ℂ)) atTop (𝓝 I) := tendsto_const_nhds
  have hBoundary := ((hBottom.sub hTop).add (hIconst.mul hVert.1)).sub
    (hIconst.mul hVert.2)
  have hMain : Tendsto (fun _ : ℕ => (13 / 6 : ℂ) * X) atTop
      (𝓝 ((13 / 6 : ℂ) * X)) := tendsto_const_nhds
  have hFactor : Tendsto (fun _ : ℕ => ((2 * Real.pi : ℂ) * I)) atTop
      (𝓝 ((2 * Real.pi : ℂ) * I)) := tendsto_const_nhds
  have hResidue := hFactor.mul
    (hMain.sub (zetaHeightMultiplicitySum_tendsto_local hX grh hT))
  have hEq : (fun n =>
      (∫ sigma in (1 / 4 : ℝ)..2,
        squaredContourIntegrand X ((sigma : ℂ) + (-(T n) : ℂ) * I)) -
      (∫ sigma in (1 / 4 : ℝ)..2,
        squaredContourIntegrand X ((sigma : ℂ) + ((T n : ℝ) : ℂ) * I)) +
      I * (∫ t in -(T n)..T n, squaredRightIntegrand X t) -
      I * (∫ t in -(T n)..T n, squaredLeftIntegrand X t)) =
      (fun n => ((2 * Real.pi : ℂ) * I) * ((13 / 6 : ℂ) * X -
        ∑ rho ∈ zetaHeightPoints_local grh (T n),
          (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho)) := by
    funext n
    simpa only [realBoundary, squaredRightIntegrand, squaredLeftIntegrand,
      Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one] using
      squaredContour_truncated_residue_local hX (hTpos n) grh (hAvoid n)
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

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology

theorem exists_squaredHorizontalEdge_bound_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X t delta : ℝ, 1 ≤ X → 4 ≤ |t| → 0 < delta → delta ≤ 1 →
      1 / delta ≤ 16 * PaperADirichletFoundation.paperUq 1 t →
      (∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |t - (divisorZeroIndex₀_val p).im|) →
      ‖squaredHorizontalEdge X t‖ ≤ squaredHorizontalBudget X C / |t| := by
  obtain ⟨C, hC, hLog⟩ := exists_horizontal_zeta_logDeriv_bound_local grh
  refine ⟨C, hC, ?_⟩
  intro X t delta hX hT hDelta hDeltaOne hReciprocal hSeparated
  have ht0 : 0 < |t| := by linarith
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
      ‖squaredContourIntegrand X ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        73 * X ^ 2 * (4614 + 2 * C) / |t| := by
    have hLogPoint := hLog sigma t delta hLo hHi (by linarith) hDelta hDeltaOne hSeparated
    have hLogLinear : ‖logDeriv riemannZeta ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        (4614 + 2 * C) * |t| := by linarith
    have hPower : ‖(X : ℂ) ^ ((sigma : ℂ) + (t : ℂ) * I)‖ ≤ X ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < X)]
      norm_num
      have h := Real.rpow_le_rpow_of_exponent_le hX hHi
      simpa only [Real.rpow_two] using h
    have hMellin := norm_paperSquaredMellin_horizontal_le hLo hHi ht0
    unfold squaredContourIntegrand scaledSquaredMellin
    rw [norm_mul, norm_neg, norm_mul]
    calc
      _ ≤ ((4614 + 2 * C) * |t|) * (X ^ 2 * (73 / t ^ 2)) :=
        mul_le_mul hLogLinear
          (mul_le_mul hPower hMellin (norm_nonneg _) (sq_nonneg X))
          (by positivity) (by positivity)
      _ = _ := by
        rw [← sq_abs t]
        field_simp
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1 / 4 : ℝ)) (b := (2 : ℝ))
    (C := 73 * X ^ 2 * (4614 + 2 * C) / |t|)
    (f := fun sigma : ℝ => squaredContourIntegrand X ((sigma : ℂ) + (t : ℂ) * I)) (fun sigma hSigma => by
      rw [uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2)] at hSigma
      exact hPoint sigma hSigma.1.le hSigma.2)
  change ‖squaredHorizontalEdge X t‖ ≤ _
  unfold squaredHorizontalEdge
  convert hInt using 1
  norm_num [squaredHorizontalBudget]
  ring

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology

theorem exists_squaredHorizontalEdges_tendsto_zero_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n : ℕ, (n : ℝ) + 4 < T n) ∧
      (∀ n rho, PaperAZetaFoundation.paperZetaCompletion rho = 0 → |rho.im| ≠ T n) ∧
      ∀ X : ℝ, 1 ≤ X →
        Tendsto (fun n => squaredHorizontalEdge X (T n)) atTop (𝓝 0) ∧
          Tendsto (fun n => squaredHorizontalEdge X (-T n)) atTop (𝓝 0) := by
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
  · intro X hX
    obtain ⟨C, hC, hBound⟩ := exists_squaredHorizontalEdge_bound_local grh
    have hBudgetTendsto := (squaredHorizontalBudget_div_tendsto_zero X C).comp hTendsto
    constructor
    · apply squeeze_zero_norm _ hBudgetTendsto
      intro n
      have h := hBound X (T n) (delta n) hX (by simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using hFour n)
        (hDelta n) (hDeltaOne n) (hReciprocal n) (hSeparated n)
      simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using h
    · apply squeeze_zero_norm _ hBudgetTendsto
      intro n
      have hRecip : 1 / delta n ≤ 16 * PaperADirichletFoundation.paperUq 1 (-T n) := by
        simpa [PaperADirichletFoundation.paperUq, abs_neg] using hReciprocal n
      have h := hBound X (-T n) (delta n) hX (by simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using hFour n)
        (hDelta n) (hDeltaOne n) hRecip (hNegative n)
      simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using h

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex MeasureTheory Set Filter ArithmeticFunction
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation

theorem squaredWeight_explicit_formula_local {X : ℝ} (hX : 1 ≤ X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    (∑' n : ℕ, (Λ n : ℂ) * paperSquaredWeight ((n : ℝ) / X)) =
      (13 / 6 : ℂ) * X -
        (∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p)) +
          squaredLeftRemainder X := by
  have hXpos : 0 < X := by linarith
  obtain ⟨T, hT, hLower, hAvoid, hEdges⟩ := exists_squaredHorizontalEdges_tendsto_zero_local grh
  have hPositive (n : ℕ) : 0 < T n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith [hLower n]
  have hTop := (hEdges X hX).1
  have hBottom := (hEdges X hX).2
  simp only [squaredHorizontalEdge, Complex.ofReal_neg] at hBottom hTop
  have hFormula := squaredContour_infinite_of_horizontal_tendsto_local hXpos grh hT hPositive hAvoid
    hBottom hTop
  rw [← (squaredRightIntegrand_perron hXpos).tsum_eq] at hFormula
  exact hFormula

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open Complex MeasureTheory Set Filter ArithmeticFunction
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation

theorem norm_squaredWeight_error_le_local {X : ℝ} (hX : 1 ≤ X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    ‖(∑' n : ℕ, (Λ n : ℂ) * paperSquaredWeight ((n : ℝ) / X)) - (13 / 6 : ℂ) * X‖ ≤
      240 * Real.sqrt X + 3000 * X ^ (1 / 4 : ℝ) := by
  have hXpos : 0 < X := by linarith
  rw [squaredWeight_explicit_formula_local hX grh]
  have hRearrange :
      (13 / 6 : ℂ) * X -
        (∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p)) +
          squaredLeftRemainder X - (13 / 6 : ℂ) * X =
        -(∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p)) +
          squaredLeftRemainder X := by ring
  rw [hRearrange]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa only [norm_neg] using norm_scaledSquaredMellin_zero_tsum_le_local hXpos grh)
    (norm_squaredLeftRemainder_le_local hXpos grh))

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory

theorem paperSquaredMangoldtMass_error_under_grh_local {X : ℝ} (hX : 1 ≤ X)
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    |paperSquaredMangoldtMass X - 13 * X / 6| ≤
      240 * Real.sqrt X + 3000 * X ^ (1 / 4 : ℝ) := by
  have hX0 : 0 < X := by linarith
  have h := norm_squaredWeight_error_le_local hX grh
  rw [← paperSquaredMangoldtMass_eq_tsum hX0] at h
  have hMain : (13 / 6 : ℂ) * X = ((13 * X / 6 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hMain, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

open MeasureTheory

theorem paperMangoldtSum_energy_budget_under_grh_local {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    (∫ x : AddCircle (1 : ℝ), ‖mangoldtSum X x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (89 / 40 : ℝ) * (X * Real.log X) := by
  exact paperMangoldtSum_energy_budget_of_explicit_error hX
    (paperSquaredMangoldtMass_error_under_grh_local (by linarith) grh)

end GoldbachAudit.PaperA
