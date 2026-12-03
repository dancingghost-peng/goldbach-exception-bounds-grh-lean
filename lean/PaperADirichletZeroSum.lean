import DirichletCompletedAudit
import PaperADirichletGrowth
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Divisor
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber
import PrimeNumberTheoremAnd.Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
The centered logarithmic-derivative zero sum for the actual Dirichlet
completion. The canonical-product differentiation argument follows the
vendored PNT+ RiemannZetaHadamard proof, generalized to a function f.
PNT+ copyright and Apache-2.0 notices are retained in the imported sources.
The theorem named `of_growth` keeps the growth obligation explicit.
-/

noncomputable section

open Complex Complex.Hadamard

set_option autoImplicit false

namespace PaperADirichletFoundation

theorem indexedZero_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (p : divisorZeroIndex₀ f Set.univ) : f (divisorZeroIndex₀_val p) = 0 := by
  have hdiv := divisor_univ_eq_analyticOrderNatAt_int hf (divisorZeroIndex₀_val p)
  have hn : Int.toNat (MeromorphicOn.divisor f Set.univ (divisorZeroIndex₀_val p)) =
      analyticOrderNatAt f (divisorZeroIndex₀_val p) := by
    rw [hdiv]
    simp
  have hindex : Fin (analyticOrderNatAt f (divisorZeroIndex₀_val p)) :=
    Fin.cast hn p.1.2
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.ne_of_gt hindex.pos)

/-- Differentiate the actual genus-one product, with its proved summability. -/
theorem logDeriv_factorization {f : ℂ → ℂ} {P : Polynomial ℂ} {z : ℂ}
    (hfac : ∀ w : ℂ, f w = Complex.exp (Polynomial.eval w P) *
      divisorCanonicalProduct 1 f Set.univ w)
    (hSum : Summable (fun p : divisorZeroIndex₀ f Set.univ =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ 2))
    (hz : ∀ p : divisorZeroIndex₀ f Set.univ, z ≠ divisorZeroIndex₀_val p) :
    logDeriv f z = Polynomial.eval z P.derivative +
      ∑' p : divisorZeroIndex₀ f Set.univ,
        (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
  let G : ℂ → ℂ := divisorCanonicalProduct 1 f Set.univ
  have hfun : f = fun w : ℂ => Complex.exp (Polynomial.eval w P) * G w := by
    funext w
    exact hfac w
  have hExpDiff : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Polynomial.eval w P)) z :=
    ((Complex.hasDerivAt_exp (Polynomial.eval z P)).comp z (P.hasDerivAt z)).differentiableAt
  have hGne : G z ≠ 0 := divisorCanonicalProduct_ne_zero_of_forall_ne 1 f hSum hz
  calc
    _ = logDeriv (fun w : ℂ => Complex.exp (Polynomial.eval w P) * G w) z := by rw [hfun]
    _ = logDeriv (fun w : ℂ => Complex.exp (Polynomial.eval w P)) z + logDeriv G z :=
      logDeriv_mul z (Complex.exp_ne_zero _) hGne hExpDiff
        (differentiableAt_divisorCanonicalProduct_univ 1 f hSum z)
    _ = _ := by
      rw [Polynomial.logDeriv_exp_eval]
      exact congrArg (fun v : ℂ => Polynomial.eval z P.derivative + v)
        (logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne hSum hz)

/-- The actual completion has a centered partial-fraction expansion. The zero
indices are those of w -> completion(w+2), so their values are rho-2.
Each zero occurs with its divisor multiplicity. -/
theorem paperCompletedL_hasSum_logDeriv_of_growth {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hGrowth : CompletionGrowth χ) :
    ∃ B : ℂ, ∀ z : ℂ, paperCompletedL χ z ≠ 0 →
      HasSum (fun p : divisorZeroIndex₀ (fun w : ℂ => paperCompletedL χ (w + 2)) Set.univ =>
        1 / (z - (divisorZeroIndex₀_val p + 2)) + 1 / divisorZeroIndex₀_val p)
        (logDeriv (paperCompletedL χ) z - B) := by
  let g : ℂ → ℂ := fun w => paperCompletedL χ (w + 2)
  have hgOrder : EntireOfOrderAtMost 1 g :=
    (paperCompletedL_order_one_of_growth hχ hGrowth).comp_add_const (by norm_num) 2
  have hgNot : ∃ w : ℂ, g w ≠ 0 := by
    refine ⟨0, ?_⟩
    simpa [g] using paperCompletedL_two_ne_zero χ
  have hSum : Summable (fun p : divisorZeroIndex₀ g Set.univ =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ 2) := by
    simpa using hgOrder.summable_norm_inv_pow_divisorZeroIndex₀ (by norm_num) hgNot
  obtain ⟨P, hDegree, hFactor⟩ := paperCompletedL_factorization_of_growth hχ hGrowth
  have hgFactor : ∀ w : ℂ, g w =
      Complex.exp (Polynomial.eval w P) * divisorCanonicalProduct 1 g Set.univ w := by
    intro w
    simpa [g] using hFactor (w + 2)
  refine ⟨Polynomial.eval 0 P.derivative, ?_⟩
  intro z hz
  have hAvoid : ∀ p : divisorZeroIndex₀ g Set.univ, z - 2 ≠ divisorZeroIndex₀_val p := by
    intro p hp
    have hzero : g (z - 2) = 0 := by
      rw [hp]
      exact indexedZero_eq_zero hgOrder.differentiable p
    exact hz (by simpa [g] using hzero)
  have hExpansion := logDeriv_factorization hgFactor hSum hAvoid
  have hDeriv : logDeriv g (z - 2) = logDeriv (paperCompletedL χ) z := by
    simp [g, logDeriv_apply, deriv_comp_add_const]
  have hConstant : Polynomial.eval (z - 2) P.derivative = Polynomial.eval 0 P.derivative := by
    rw [Polynomial.eq_X_add_C_of_degree_le_one hDegree]
    simp
  rw [hDeriv, hConstant] at hExpansion
  have hs := summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hSum hAvoid
  have hValue : (∑' p : divisorZeroIndex₀ g Set.univ,
      (1 / (z - 2 - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p)) =
      logDeriv (paperCompletedL χ) z - Polynomial.eval 0 P.derivative := by
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hExpansion.symm)
  have hsum := hs.hasSum
  rw [hValue] at hsum
  convert hsum using 1
  funext p
  congr 2
  ring

/-- The centered zero expansion for a nonprincipal primitive character. All
finite-order inputs, including growth, are now proved by the imported modules. -/
theorem paperCompletedL_hasSum_logDeriv {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) :
    ∃ B : ℂ, ∀ z : ℂ, paperCompletedL χ z ≠ 0 →
      HasSum (fun p : divisorZeroIndex₀ (fun w : ℂ => paperCompletedL χ (w + 2)) Set.univ =>
        1 / (z - (divisorZeroIndex₀_val p + 2)) + 1 / divisorZeroIndex₀_val p)
        (logDeriv (paperCompletedL χ) z - B) :=
  paperCompletedL_hasSum_logDeriv_of_growth hχ (paperCompletedL_growth hχ hPrimitive)

end PaperADirichletFoundation

#check PaperADirichletFoundation.paperCompletedL_hasSum_logDeriv_of_growth
#print axioms PaperADirichletFoundation.paperCompletedL_hasSum_logDeriv_of_growth
#check PaperADirichletFoundation.paperCompletedL_hasSum_logDeriv
#print axioms PaperADirichletFoundation.paperCompletedL_hasSum_logDeriv
