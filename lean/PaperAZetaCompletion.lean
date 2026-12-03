import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard
import Mathlib.Analysis.Calculus.LogDeriv

/-!
The conductor-one completion in Paper A is the entire extension 2 * xi.
It agrees with s(s-1) times the meromorphic completed zeta function away
from zero and one, and has the correct nonzero continuation values at both
points. This file reuses the PNT+ xi and Hadamard development by Matteo
Cipollina, vendored under Apache-2.0 at the fixed upstream revision recorded
in PrimeNumberTheoremAnd/UPSTREAM.md.
-/

noncomputable section

set_option autoImplicit false

open Complex Set

namespace PaperAZetaFoundation

/-- The entire, pole-removed conductor-one completion in the paper. -/
def paperZetaCompletion (s : ℂ) : ℂ := 2 * Complex.riemannXi s

theorem paperZetaCompletion_differentiable :
    Differentiable ℂ paperZetaCompletion :=
  (differentiable_const (2 : ℂ)).mul Complex.differentiable_riemannXi

theorem paperZetaCompletion_zero : paperZetaCompletion 0 = 1 := by
  rw [paperZetaCompletion, Complex.riemannXi_zero]
  norm_num

theorem paperZetaCompletion_zero_ne_zero : paperZetaCompletion 0 ≠ 0 := by
  rw [paperZetaCompletion_zero]
  norm_num

theorem paperZetaCompletion_nontrivial : ∃ s : ℂ, paperZetaCompletion s ≠ 0 :=
  ⟨0, paperZetaCompletion_zero_ne_zero⟩

theorem paperZetaCompletion_one_sub (s : ℂ) :
    paperZetaCompletion (1 - s) = paperZetaCompletion s := by
  simp only [paperZetaCompletion, Complex.riemannXi_one_sub]

theorem paperZetaCompletion_one : paperZetaCompletion 1 = 1 := by
  simpa only [sub_zero, paperZetaCompletion_zero] using paperZetaCompletion_one_sub 0

/-- Agreement with the product in the paper at the ordinary, non-pole points. -/
theorem paperZetaCompletion_eq_raw {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    paperZetaCompletion s = s * (s - 1) * completedRiemannZeta s := by
  rw [paperZetaCompletion, Complex.riemannXi_eq_mul_completedRiemannZeta hs0 hs1]
  ring

/-- The scalar normalization cancels from the logarithmic derivative at every point. -/
theorem logDeriv_paperZetaCompletion (s : ℂ) :
    logDeriv paperZetaCompletion s = logDeriv Complex.riemannXi s := by
  unfold paperZetaCompletion
  exact logDeriv_const_mul s (2 : ℂ) (by norm_num)

/-- The proved order-one xi bound is preserved by the paper's factor of two. -/
theorem paperZetaCompletion_order_one :
    Complex.Hadamard.EntireOfOrderAtMost (1 : ℝ) paperZetaCompletion := by
  refine ⟨paperZetaCompletion_differentiable, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hXi⟩ := riemannXi_entireOfOrderAtMost_one.exists_bound hε
  refine ⟨C + 1, by positivity, ?_⟩
  intro z
  have hBase : 1 ≤ (1 + ‖z‖) ^ ((1 : ℝ) + ε) :=
    Real.one_le_rpow (by linarith [norm_nonneg z]) (by linarith)
  have hLog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  calc
    ‖paperZetaCompletion z‖ = 2 * ‖Complex.riemannXi z‖ := by
      simp [paperZetaCompletion]
    _ ≤ 2 * Real.exp (C * (1 + ‖z‖) ^ ((1 : ℝ) + ε)) :=
      mul_le_mul_of_nonneg_left (hXi z) (by norm_num)
    _ = Real.exp (Real.log 2 + C * (1 + ‖z‖) ^ ((1 : ℝ) + ε)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp ((C + 1) * (1 + ‖z‖) ^ ((1 : ℝ) + ε)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hBase, hLog]

theorem analyticOrderNatAt_paperZetaCompletion_zero :
    analyticOrderNatAt paperZetaCompletion 0 = 0 := by
  by_contra h
  exact paperZetaCompletion_zero_ne_zero
    (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)

/-- Hadamard factorization of the actual paper completion, with no growth input. -/
theorem paperZetaCompletion_factorization :
    ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧ ∀ z : ℂ,
      paperZetaCompletion z = Complex.exp (Polynomial.eval z P) *
        Complex.Hadamard.divisorCanonicalProduct 1 paperZetaCompletion Set.univ z := by
  obtain ⟨P, hDegree, hFactor⟩ := Complex.Hadamard.hadamard_factorization_of_order
    (f := paperZetaCompletion) (ρ := (1 : ℝ)) (by norm_num)
    paperZetaCompletion_nontrivial paperZetaCompletion_order_one
  refine ⟨P, by simpa using hDegree, ?_⟩
  intro z
  simpa only [Nat.floor_one, analyticOrderNatAt_paperZetaCompletion_zero, pow_zero,
    mul_one] using hFactor z

theorem paperZetaCompletion_zeros_summable :
    Summable (fun p : Complex.Hadamard.divisorZeroIndex₀ paperZetaCompletion Set.univ =>
      ‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)) := by
  simpa using
    (Complex.Hadamard.EntireOfOrderAtMost.summable_norm_inv_pow_divisorZeroIndex₀
      (ρ := (1 : ℝ)) (f := paperZetaCompletion) paperZetaCompletion_order_one
      (by norm_num) paperZetaCompletion_nontrivial)

end PaperAZetaFoundation

#check PaperAZetaFoundation.paperZetaCompletion_differentiable
#print axioms PaperAZetaFoundation.paperZetaCompletion_differentiable
#check PaperAZetaFoundation.paperZetaCompletion_zero
#print axioms PaperAZetaFoundation.paperZetaCompletion_zero
#check PaperAZetaFoundation.paperZetaCompletion_zero_ne_zero
#print axioms PaperAZetaFoundation.paperZetaCompletion_zero_ne_zero
#check PaperAZetaFoundation.paperZetaCompletion_nontrivial
#print axioms PaperAZetaFoundation.paperZetaCompletion_nontrivial
#check PaperAZetaFoundation.paperZetaCompletion_one_sub
#print axioms PaperAZetaFoundation.paperZetaCompletion_one_sub
#check PaperAZetaFoundation.paperZetaCompletion_one
#print axioms PaperAZetaFoundation.paperZetaCompletion_one
#check PaperAZetaFoundation.paperZetaCompletion_eq_raw
#print axioms PaperAZetaFoundation.paperZetaCompletion_eq_raw
#check PaperAZetaFoundation.logDeriv_paperZetaCompletion
#print axioms PaperAZetaFoundation.logDeriv_paperZetaCompletion
#check PaperAZetaFoundation.paperZetaCompletion_order_one
#print axioms PaperAZetaFoundation.paperZetaCompletion_order_one
#check PaperAZetaFoundation.analyticOrderNatAt_paperZetaCompletion_zero
#print axioms PaperAZetaFoundation.analyticOrderNatAt_paperZetaCompletion_zero
#check PaperAZetaFoundation.paperZetaCompletion_factorization
#print axioms PaperAZetaFoundation.paperZetaCompletion_factorization
#check PaperAZetaFoundation.paperZetaCompletion_zeros_summable
#print axioms PaperAZetaFoundation.paperZetaCompletion_zeros_summable
