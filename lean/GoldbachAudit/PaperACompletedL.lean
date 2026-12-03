import GoldbachAudit.PaperAGrh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The conductor-normalized completed L-function for the nonprincipal branch of
Paper A.  This uses Mathlib's actual Dirichlet L-function and archimedean
Gamma factor.  Entireness, a nonzero value, the functional equation and the
identification of critical-strip zeros are proved here.  A finite-order
growth bound is still needed before invoking a Hadamard factorization.

The principal character of conductor one requires a separate removable-pole
construction at zero and one.
-/

set_option autoImplicit false

namespace GoldbachAudit.PaperA

open Complex

variable {q : ℕ} [NeZero q]

open scoped Classical in
/-- The parity appearing in the completion, taking the complex values zero or one. -/
noncomputable def completedParity (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ.Even then 0 else 1

/-- The paper's completed L-function for a nonprincipal primitive character.
The conductor factor is absent from Mathlib's `completedLFunction`. -/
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

/-- The genuine conductor-normalized completion is entire for nonprincipal characters. -/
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

/-- The completion equals the Gamma-factor expression in the paper on Re s > 0. -/
theorem paperCompletedL_eq_gamma (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    paperCompletedL χ s =
      (q : ℂ) ^ ((s + completedParity χ) / 2) *
        Complex.Gammaℝ (s + completedParity χ) * DirichletCharacter.LFunction χ s := by
  rw [paperCompletedL, completedL_eq_L_mul_gamma χ hs, gammaFactor_eq_parity]
  ring

/-- No spurious zero is introduced by the conductor or Gamma factors on Re s > 0. -/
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

/-- A concrete nonzero value for the nontriviality input of Hadamard factorization. -/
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

/-- The conductor normalization makes the primitive functional equation symmetric. -/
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

/-- The GRH assumption transfers to the actual completed function on the critical strip. -/
theorem paperCompletedL_strip_zero_re (grh : PrimitiveDirichletGRH)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (hzero : paperCompletedL χ s = 0) :
    s.re = 1 / 2 :=
  grh q χ hχ s hs0 hs1 ((paperCompletedL_zero_iff χ hs0).mp hzero)

end GoldbachAudit.PaperA
