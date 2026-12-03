import PaperADirichletZeroSum
import PaperADirichletZeroLocation
import PaperADirichletSymmetry
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
The real-part argument turning a centered partial-fraction expansion into
the positive zero kernel of Paper A. The analytic hypotheses are displayed
in the generic theorem. Its intended inputs are the proved completion
growth, zero location, GRH and conjugate functional equation.
-/

noncomputable section

open Complex Set Filter
open scoped Topology

set_option autoImplicit false

namespace PaperADirichletFoundation

/-- A nonzero entire function has a nonzero point on the critical line. -/
theorem exists_critical_nonzero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hNot : ∃ z : ℂ, f z ≠ 0) :
    ∃ t : ℝ, f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  by_contra hExists
  have h : ∀ t : ℝ, f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0 := by
    intro t
    by_contra ht
    exact hExists ⟨t, ht⟩
  have hAccum : (1 / 2 : ℂ) ∈ closure ({z : ℂ | f z = 0} \ {(1 / 2 : ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro epsilon hEpsilon
    let z : ℂ := (1 / 2 : ℂ) + ((epsilon / 2 : ℝ) : ℂ) * Complex.I
    refine ⟨z, ⟨h (epsilon / 2), ?_⟩, ?_⟩
    · simp only [mem_singleton_iff]
      intro hz
      have hi := congrArg Complex.im hz
      dsimp [z] at hi
      norm_num at hi
      linarith
    · have hDifference : z - (1 / 2 : ℂ) = ((epsilon / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp [z]
        ring
      rw [dist_comm, dist_eq_norm, hDifference, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < epsilon / 2)]
      linarith
  have hAnalytic : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hZero := hAnalytic.eqOn_zero_of_preconnected_of_mem_closure
    isPreconnected_univ (mem_univ (1 / 2 : ℂ)) hAccum
  obtain ⟨z, hz⟩ := hNot
  exact hz (hZero (mem_univ z))

theorem reciprocal_re_on_critical {rho : ℂ} (hRho : rho.re = 1 / 2) (u : ℝ) :
    (1 / ((1 / 2 : ℂ) + (u : ℂ) * Complex.I - rho)).re = 0 := by
  simp [one_div, Complex.inv_re, Complex.sub_re, hRho]

theorem reciprocal_re_at_two {rho : ℂ} (hRho : rho.re = 1 / 2) (t : ℝ) :
    (1 / ((2 : ℂ) + (t : ℂ) * Complex.I - rho)).re =
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - rho.im) ^ 2) := by
  rw [one_div, Complex.inv_re]
  simp [Complex.normSq_apply, hRho, pow_two]
  ring

/-- The constant in the zero expansion cancels by taking real parts at a
nonzero point on the critical line. The resulting kernel is positive. -/
theorem zeroKernel_hasSum_of_logDerivExpansion {iota : Type*}
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hNot : ∃ z : ℂ, f z ≠ 0)
    (rho : iota → ℂ) (hRho : ∀ i, (rho i).re = 1 / 2)
    (hExpansion : ∃ B : ℂ, ∀ z : ℂ, f z ≠ 0 →
      HasSum (fun i => 1 / (z - rho i) + 1 / (rho i - 2)) (logDeriv f z - B))
    (hCritical : ∀ u : ℝ, f ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) ≠ 0 →
      (logDeriv f ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)).re = 0)
    (t : ℝ) (hTarget : f ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    HasSum (fun i => (3 / 2 : ℝ) /
      ((3 / 2 : ℝ) ^ 2 + (t - (rho i).im) ^ 2))
      (logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)).re := by
  obtain ⟨B, hB⟩ := hExpansion
  obtain ⟨u, hu⟩ := exists_critical_nonzero hf hNot
  have hAt := Complex.reCLM.hasSum (hB ((2 : ℂ) + (t : ℂ) * Complex.I) hTarget)
  have hAtCritical := Complex.reCLM.hasSum (hB ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) hu)
  have hDifference := hAt.sub hAtCritical
  have hValues :
      (logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I) - B).re -
        (logDeriv f ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) - B).re =
      (logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)).re := by
    simp only [Complex.sub_re, hCritical u hu]
    ring
  change HasSum (fun i =>
    (1 / ((2 : ℂ) + (t : ℂ) * Complex.I - rho i) + 1 / (rho i - 2)).re -
      (1 / ((1 / 2 : ℂ) + (u : ℂ) * Complex.I - rho i) + 1 / (rho i - 2)).re)
    ((logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I) - B).re -
      (logDeriv f ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) - B).re) at hDifference
  rw [hValues] at hDifference
  convert hDifference using 1
  funext i
  simp only [Complex.add_re, reciprocal_re_on_critical (hRho i) u,
    reciprocal_re_at_two (hRho i) t]
  ring

/-- Under the paper's actual GRH hypothesis, the positive zero kernel is
the real logarithmic derivative of the genuine completion on Re s=2. -/
theorem paperCompletedL_zeroKernel_hasSum {q : ℕ} [NeZero q]
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    HasSum (fun p : Complex.Hadamard.divisorZeroIndex₀
        (fun w : ℂ => paperCompletedL χ (w + 2)) Set.univ =>
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 +
        (t - (Complex.Hadamard.divisorZeroIndex₀_val p).im) ^ 2))
      (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)).re := by
  let g : ℂ → ℂ := fun w => paperCompletedL χ (w + 2)
  let rho : Complex.Hadamard.divisorZeroIndex₀ g Set.univ → ℂ :=
    fun p => Complex.Hadamard.divisorZeroIndex₀_val p + 2
  have hg : Differentiable ℂ g :=
    (paperCompletedL_differentiable hχ).comp (by fun_prop)
  have hRho : ∀ p, (rho p).re = 1 / 2 := by
    intro p
    exact paperCompletedL_zero_re_eq_half grh hχ hPrimitive (indexedZero_eq_zero hg p)
  obtain ⟨B, hB⟩ := paperCompletedL_hasSum_logDeriv hχ hPrimitive
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, paperCompletedL χ z ≠ 0 →
      HasSum (fun p : Complex.Hadamard.divisorZeroIndex₀ g Set.univ =>
        1 / (z - rho p) + 1 / (rho p - 2)) (logDeriv (paperCompletedL χ) z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, add_sub_cancel_right] using hB z hz
  have hCritical : ∀ u : ℝ,
      paperCompletedL χ ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) ≠ 0 →
      (logDeriv (paperCompletedL χ) ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)).re = 0 := by
    intro u hu
    exact paperCompletedL_logDeriv_re_zero hχ hPrimitive (by simp) hu
  have hKernel := zeroKernel_hasSum_of_logDerivExpansion
    (paperCompletedL_differentiable hχ) (paperCompletedL_nontrivial χ)
    rho hRho hExpansion hCritical t
    (paperCompletedL_ne_zero_of_one_lt_re χ (by simp))
  simpa [rho] using hKernel

end PaperADirichletFoundation

#check PaperADirichletFoundation.zeroKernel_hasSum_of_logDerivExpansion
#print axioms PaperADirichletFoundation.zeroKernel_hasSum_of_logDerivExpansion
#check PaperADirichletFoundation.paperCompletedL_zeroKernel_hasSum
#print axioms PaperADirichletFoundation.paperCompletedL_zeroKernel_hasSum
