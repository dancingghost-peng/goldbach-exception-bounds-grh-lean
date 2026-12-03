import DirichletCompletedAudit
import PaperADirichletGrowth
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
Zero location for the actual nonprincipal primitive Dirichlet completion.
Nonvanishing in the right closed half-plane and the functional equation
exclude both boundary lines and all points outside the critical strip.
The GRH definition below matches the quantifiers of the Paper A audit.
-/

set_option autoImplicit false

namespace PaperADirichletFoundation

open Complex

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- Inversion preserves the conductor and therefore primitivity. -/
theorem primitive_inv {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    χ⁻¹.IsPrimitive := by
  simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ

omit [NeZero q] in
theorem nonprincipal_inv {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : χ⁻¹ ≠ 1 := by
  intro h
  apply hχ
  have hi := congrArg (fun ψ : DirichletCharacter ℂ q => ψ⁻¹) h
  simpa using hi

/-- Nonprincipal completions do not vanish on the closed right half-plane. -/
theorem paperCompletedL_ne_zero_of_one_le_re {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) : paperCompletedL χ s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  exact fun hz => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs
    ((paperCompletedL_zero_iff χ hs0).mp hz)

/-- The inverse-character functional equation rules out the entire closed
left half-plane without a separate root-number nonvanishing assumption. -/
theorem paperCompletedL_ne_zero_of_re_nonpos {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) {s : ℂ} (hs : s.re ≤ 0) :
    paperCompletedL χ s ≠ 0 := by
  intro hz
  have hReflect := paperCompletedL_one_sub (primitive_inv hPrimitive) s
  simp only [inv_inv, hz, mul_zero] at hReflect
  have hRight : 1 ≤ (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact paperCompletedL_ne_zero_of_one_le_re (nonprincipal_inv hχ) hRight hReflect

/-- All zeros of the actual nonprincipal primitive completion lie in the
open critical strip. This theorem does not use GRH. -/
theorem paperCompletedL_zero_in_strip {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) {s : ℂ}
    (hz : paperCompletedL χ s = 0) : 0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra hs
    exact paperCompletedL_ne_zero_of_re_nonpos hχ hPrimitive (le_of_not_gt hs) hz
  · by_contra hs
    exact paperCompletedL_ne_zero_of_one_le_re hχ (le_of_not_gt hs) hz

/-- GRH at all primitive conductors and all heights, stated for zeros of
the actual Mathlib LFunction in the open critical strip. -/
def PrimitiveDirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 →
      s.re = 1 / 2

/-- The full completion-zero critical-line assertion follows from exactly
the Paper A GRH hypothesis, using the proved open-strip location. -/
theorem paperCompletedL_zero_re_eq_half (grh : PrimitiveDirichletGRH)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive)
    {s : ℂ} (hz : paperCompletedL χ s = 0) : s.re = 1 / 2 := by
  obtain ⟨hs0, hs1⟩ := paperCompletedL_zero_in_strip hχ hPrimitive hz
  exact grh q χ hPrimitive s hs0 hs1 ((paperCompletedL_zero_iff χ hs0).mp hz)

end PaperADirichletFoundation

#check PaperADirichletFoundation.paperCompletedL_zero_in_strip
#print axioms PaperADirichletFoundation.paperCompletedL_zero_in_strip
#print PaperADirichletFoundation.PrimitiveDirichletGRH
#check PaperADirichletFoundation.paperCompletedL_zero_re_eq_half
#print axioms PaperADirichletFoundation.paperCompletedL_zero_re_eq_half
