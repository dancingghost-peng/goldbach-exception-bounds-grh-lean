import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order

/-!
The nonprincipal completion from the local Paper A audit, checked separately
against Lean 4.35 and the general finite-order Hadamard theorem.

The formulas for `completedParity` and `paperCompletedL`, and the elementary
entireness/nonzero proofs, are migrated from
`E:/科研/数学/哥德巴赫猜想/论文Lean审阅/GoldbachAudit/PaperACompletedL.lean`.
The additional factorization theorem explicitly assumes the epsilon-family
growth estimate. This file does not establish that growth estimate.
The principal character of conductor one requires its pole-removal branch.
-/

set_option autoImplicit false

namespace PaperADirichletFoundation

open Complex

variable {q : ℕ} [NeZero q]

open scoped Classical in
noncomputable def completedParity (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ.Even then 0 else 1

noncomputable def paperCompletedL (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q : ℂ) ^ ((s + completedParity χ) / 2) *
    DirichletCharacter.completedLFunction χ s

omit [NeZero q] in
theorem completedParity_re_nonneg (χ : DirichletCharacter ℂ q) :
    0 ≤ (completedParity χ).re := by
  classical
  unfold completedParity
  split_ifs <;> norm_num

omit [NeZero q] in
theorem gammaFactor_eq_parity (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.gammaFactor χ s = Complex.Gammaℝ (s + completedParity χ) := by
  classical
  unfold DirichletCharacter.gammaFactor completedParity
  split_ifs <;> simp

theorem conductorFactor_ne_zero (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (q : ℂ) ^ ((s + completedParity χ) / 2) ≠ 0 := by
  apply Complex.cpow_ne_zero_iff.mpr
  left
  exact_mod_cast NeZero.ne q

theorem conductorFactor_differentiable (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ ((s + completedParity χ) / 2)) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hlinear : Differentiable ℂ (fun s : ℂ => (s + completedParity χ) / 2) := by
    fun_prop
  exact hlinear.const_cpow (Or.inl hq)

theorem paperCompletedL_differentiable {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Differentiable ℂ (paperCompletedL χ) :=
  (conductorFactor_differentiable χ).mul
    (DirichletCharacter.differentiable_completedLFunction hχ)

omit [NeZero q] in
theorem gammaFactor_ne_zero_of_re_pos (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rw [gammaFactor_eq_parity]
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp only [Complex.add_re]
  linarith [completedParity_re_nonneg χ]

theorem completedL_eq_L_mul_gamma (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.completedLFunction χ s =
      DirichletCharacter.LFunction χ s * DirichletCharacter.gammaFactor χ s := by
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  exact ((eq_div_iff (gammaFactor_ne_zero_of_re_pos χ hs)).mp
    (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0))).symm

theorem paperCompletedL_eq_gamma (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    paperCompletedL χ s =
      (q : ℂ) ^ ((s + completedParity χ) / 2) *
        Complex.Gammaℝ (s + completedParity χ) * DirichletCharacter.LFunction χ s := by
  rw [paperCompletedL, completedL_eq_L_mul_gamma χ hs, gammaFactor_eq_parity]
  ring

theorem paperCompletedL_zero_iff (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    paperCompletedL χ s = 0 ↔ DirichletCharacter.LFunction χ s = 0 := by
  rw [paperCompletedL, completedL_eq_L_mul_gamma χ hs]
  simp only [mul_eq_zero, conductorFactor_ne_zero χ s,
    gammaFactor_ne_zero_of_re_pos χ hs, false_or, or_false]

theorem paperCompletedL_ne_zero_of_one_lt_re (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : paperCompletedL χ s ≠ 0 := by
  have hL : DirichletCharacter.LFunction χ s ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs
  exact fun h => hL ((paperCompletedL_zero_iff χ (by linarith)).mp h)

theorem paperCompletedL_two_ne_zero (χ : DirichletCharacter ℂ q) :
    paperCompletedL χ 2 ≠ 0 :=
  paperCompletedL_ne_zero_of_one_lt_re χ (by norm_num)

theorem paperCompletedL_nontrivial (χ : DirichletCharacter ℂ q) :
    ∃ s : ℂ, paperCompletedL χ s ≠ 0 :=
  ⟨2, paperCompletedL_two_ne_zero χ⟩

omit [NeZero q] in
theorem completedParity_inv (χ : DirichletCharacter ℂ q) :
    completedParity χ⁻¹ = completedParity χ := by
  classical
  have heven : (χ⁻¹).Even ↔ χ.Even := by
    simp [DirichletCharacter.Even, MulChar.inv_apply_eq_inv']
  simp [completedParity, heven]

theorem paperCompletedL_one_sub {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (s : ℂ) :
    paperCompletedL χ (1 - s) =
      DirichletCharacter.rootNumber χ * paperCompletedL χ⁻¹ s := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  unfold paperCompletedL
  rw [hχ.completedLFunction_one_sub s, completedParity_inv]
  have hpow : (q : ℂ) ^ ((1 - s + completedParity χ) / 2) *
      (q : ℂ) ^ (s - 1 / 2) = (q : ℂ) ^ ((s + completedParity χ) / 2) := by
    rw [← Complex.cpow_add _ _ hq]
    congr 1
    ring
  calc
    _ = ((q : ℂ) ^ ((1 - s + completedParity χ) / 2) *
        (q : ℂ) ^ (s - 1 / 2)) *
          (DirichletCharacter.rootNumber χ * DirichletCharacter.completedLFunction χ⁻¹ s) := by ring
    _ = _ := by rw [hpow]; ring

/-- The remaining order-one growth obligation, for each fixed character. -/
def CompletionGrowth (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ z : ℂ,
    ‖paperCompletedL χ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ((1 : ℝ) + ε))

theorem paperCompletedL_order_at_two (χ : DirichletCharacter ℂ q) :
    analyticOrderNatAt (paperCompletedL χ) 2 = 0 := by
  by_contra h
  exact paperCompletedL_two_ne_zero χ (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)

/-- Entireness is proved here; only the displayed growth estimate is assumed. -/
theorem paperCompletedL_order_one_of_growth {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hGrowth : CompletionGrowth χ) :
    Complex.Hadamard.EntireOfOrderAtMost 1 (paperCompletedL χ) :=
  ⟨paperCompletedL_differentiable hχ, hGrowth⟩

/-- Hadamard factorization of the actual completion, conditional on growth.
The center is 2, where the completion is already proved nonzero. -/
theorem paperCompletedL_factorization_of_growth {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hGrowth : CompletionGrowth χ) :
    ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧ ∀ z : ℂ,
      paperCompletedL χ z = Complex.exp (Polynomial.eval (z - 2) P) *
        Complex.Hadamard.divisorCanonicalProduct 1
          (fun w : ℂ => paperCompletedL χ (w + 2)) Set.univ (z - 2) := by
  obtain ⟨P, hDegree, hFactor⟩ :=
    Complex.Hadamard.hadamard_factorization_of_order_centered
      (f := paperCompletedL χ) (ρ := 1) (by norm_num) 2
      (paperCompletedL_nontrivial χ) (paperCompletedL_order_one_of_growth hχ hGrowth)
  refine ⟨P, ?_, ?_⟩
  · simpa using hDegree
  · intro z
    simpa [paperCompletedL_order_at_two] using hFactor z

/-- The genus-one zero sum needed for the product, with growth still explicit. -/
theorem paperCompletedL_zeros_summable_of_growth {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hGrowth : CompletionGrowth χ) :
    Summable (fun p : Complex.Hadamard.divisorZeroIndex₀ (paperCompletedL χ) Set.univ =>
      ‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹ ^ 2) := by
  simpa using
    (paperCompletedL_order_one_of_growth hχ hGrowth).summable_norm_inv_pow_divisorZeroIndex₀
      (by norm_num) (paperCompletedL_nontrivial χ)

end PaperADirichletFoundation

#print PaperADirichletFoundation.CompletionGrowth
#check PaperADirichletFoundation.paperCompletedL_differentiable
#print axioms PaperADirichletFoundation.paperCompletedL_differentiable
#check PaperADirichletFoundation.paperCompletedL_two_ne_zero
#print axioms PaperADirichletFoundation.paperCompletedL_two_ne_zero
#check PaperADirichletFoundation.paperCompletedL_factorization_of_growth
#print axioms PaperADirichletFoundation.paperCompletedL_factorization_of_growth
#check PaperADirichletFoundation.paperCompletedL_zeros_summable_of_growth
#print axioms PaperADirichletFoundation.paperCompletedL_zeros_summable_of_growth
