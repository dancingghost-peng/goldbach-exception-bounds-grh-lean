import PaperAZeroKernel
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
The constant-seven absolute comparison for the zero expansion at
Re s = 1/4 and Re s = 2, and its application to the genuine completion.
The final theorem takes only the actual primitive Dirichlet GRH input.
-/

noncomputable section

open Complex Complex.Hadamard

set_option autoImplicit false

namespace PaperADirichletFoundation

/-- Each critical-line zero contributes at most seven times its positive
Poisson kernel to the difference of the two logarithmic derivatives. -/
theorem reciprocal_difference_le_seven_kernel {rho : ℂ}
    (hRho : rho.re = 1 / 2) (t : ℝ) :
    ‖1 / ((1 / 4 : ℂ) + (t : ℂ) * Complex.I - rho) -
      1 / ((2 : ℂ) + (t : ℂ) * Complex.I - rho)‖ ≤
      7 * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - rho.im) ^ 2)) := by
  let a : ℂ := (1 / 4 : ℂ) + (t : ℂ) * Complex.I - rho
  let b : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I - rho
  have hA : a ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    norm_num [a, hRho] at h
  have hB : b ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    norm_num [b, hRho] at h
  have hANorm : 0 < ‖a‖ := norm_pos_iff.mpr hA
  have hBNorm : 0 < ‖b‖ := norm_pos_iff.mpr hB
  have hASq : ‖a‖ ^ 2 = (1 / 4 : ℝ) ^ 2 + (t - rho.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [a, Complex.normSq_apply, hRho]
    ring
  have hBSq : ‖b‖ ^ 2 = (3 / 2 : ℝ) ^ 2 + (t - rho.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [b, Complex.normSq_apply, hRho]
    ring
  have hRatio : ‖b‖ ≤ 6 * ‖a‖ := by
    nlinarith only [hASq, hBSq, sq_nonneg (t - rho.im), hANorm, hBNorm]
  have hDifference : 1 / a - 1 / b = (7 / 4 : ℂ) / (a * b) := by
    field_simp
    dsimp [a, b]
    ring
  have hNorm : ‖1 / a - 1 / b‖ = (7 / 4 : ℝ) / (‖a‖ * ‖b‖) := by
    rw [hDifference, norm_div, norm_mul]
    norm_num
  have hBound : (7 / 4 : ℝ) / (‖a‖ * ‖b‖) ≤ (21 / 2 : ℝ) / ‖b‖ ^ 2 := by
    apply (div_le_div_iff₀ (mul_pos hANorm hBNorm) (sq_pos_of_pos hBNorm)).2
    nlinarith only [mul_le_mul_of_nonneg_right hRatio (le_of_lt hBNorm)]
  change ‖1 / a - 1 / b‖ ≤ _
  rw [hNorm]
  calc
    _ ≤ (21 / 2 : ℝ) / ‖b‖ ^ 2 := hBound
    _ = _ := by rw [hBSq]; ring

/-- Constants in the two centered expansions cancel before any norm is
taken. A proved positive kernel sum then gives absolute control. -/
theorem logDeriv_difference_le_seven_of_kernel {iota : Type*}
    {f : ℂ → ℂ} (rho : iota → ℂ) (hRho : ∀ i, (rho i).re = 1 / 2)
    (hExpansion : ∃ B : ℂ, ∀ z : ℂ, f z ≠ 0 →
      HasSum (fun i => 1 / (z - rho i) + 1 / (rho i - 2)) (logDeriv f z - B))
    (t : ℝ) (hLeft : f ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hRight : f ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hKernel : HasSum (fun i => (3 / 2 : ℝ) /
      ((3 / 2 : ℝ) ^ 2 + (t - (rho i).im) ^ 2))
      (logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)).re) :
    ‖logDeriv f ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) -
      logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      7 * (logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)).re := by
  obtain ⟨B, hB⟩ := hExpansion
  have hDifference := (hB ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) hLeft).sub
    (hB ((2 : ℂ) + (t : ℂ) * Complex.I) hRight)
  have hDifference' : HasSum (fun i =>
      1 / ((1 / 4 : ℂ) + (t : ℂ) * Complex.I - rho i) -
        1 / ((2 : ℂ) + (t : ℂ) * Complex.I - rho i))
      (logDeriv f ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) -
        logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    convert hDifference using 1
    · funext i
      ring
    · ring
  exact hDifference'.norm_le_of_bounded (hKernel.mul_left (7 : ℝ))
    (fun i => reciprocal_difference_le_seven_kernel (hRho i) t)

/-- GRH implies the constant-seven estimate for the actual primitive
nonprincipal Dirichlet completion, with no separate absolute zero-sum input. -/
theorem paperCompletedL_logDeriv_difference_le_seven {q : ℕ} [NeZero q]
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    ‖logDeriv (paperCompletedL χ) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) -
      logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      7 * (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)).re := by
  let g : ℂ → ℂ := fun w => paperCompletedL χ (w + 2)
  let rho : divisorZeroIndex₀ g Set.univ → ℂ := fun p => divisorZeroIndex₀_val p + 2
  have hg : Differentiable ℂ g :=
    (paperCompletedL_differentiable hχ).comp (by fun_prop)
  have hRho : ∀ p, (rho p).re = 1 / 2 := by
    intro p
    exact paperCompletedL_zero_re_eq_half grh hχ hPrimitive (indexedZero_eq_zero hg p)
  obtain ⟨B, hB⟩ := paperCompletedL_hasSum_logDeriv hχ hPrimitive
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, paperCompletedL χ z ≠ 0 →
      HasSum (fun p : divisorZeroIndex₀ g Set.univ =>
        1 / (z - rho p) + 1 / (rho p - 2)) (logDeriv (paperCompletedL χ) z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, add_sub_cancel_right] using hB z hz
  have hLeft : paperCompletedL χ ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro hz
    have hRe := paperCompletedL_zero_re_eq_half grh hχ hPrimitive hz
    norm_num at hRe
  have hRight : paperCompletedL χ ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    paperCompletedL_ne_zero_of_one_lt_re χ (by simp)
  have hKernel : HasSum (fun p : divisorZeroIndex₀ g Set.univ =>
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - (rho p).im) ^ 2))
      (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)).re := by
    simpa [rho] using paperCompletedL_zeroKernel_hasSum grh hχ hPrimitive t
  exact logDeriv_difference_le_seven_of_kernel rho hRho hExpansion t hLeft hRight hKernel

end PaperADirichletFoundation

#check PaperADirichletFoundation.reciprocal_difference_le_seven_kernel
#print axioms PaperADirichletFoundation.reciprocal_difference_le_seven_kernel
#check PaperADirichletFoundation.logDeriv_difference_le_seven_of_kernel
#print axioms PaperADirichletFoundation.logDeriv_difference_le_seven_of_kernel
#check PaperADirichletFoundation.paperCompletedL_logDeriv_difference_le_seven
#print axioms PaperADirichletFoundation.paperCompletedL_logDeriv_difference_le_seven
