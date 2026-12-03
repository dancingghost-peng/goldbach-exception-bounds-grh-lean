import PaperACharacterInduction

/-! Finite error propagation with all actual rational coefficients and induction costs. -/

noncomputable section

open Finset
open scoped BigOperators
open Classical

set_option autoImplicit false

namespace GoldbachAudit.PaperA

variable {h : ℕ} [NeZero h]

theorem paperRationalCharacter_error_of_primitive_bounds {X : ℝ} (hX : 1 ≤ X)
    (beta : ℝ) (a : (ZMod h)ˣ) (I : ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hPrimitive : ∀ χ : DirichletCharacter ℂ h,
      ‖paperFiniteCharacterSum X beta χ.primitiveCharacter -
        (if χ.primitiveCharacter = 1 then I else 0)‖ ≤ E) :
    ‖paperFiniteRationalSum X beta a - paperArcCoefficient h * I‖ ≤
      E * Real.sqrt (Nat.totient h) +
        paperNonunitCost X h * (Real.sqrt (Nat.totient h) + 1) := by
  have hWeighted : ‖(∑ χ : DirichletCharacter ℂ h,
      paperRationalCharacterCoefficient a χ * paperFiniteCharacterSum X beta χ.primitiveCharacter) -
        paperArcCoefficient h * I‖ ≤ E * Real.sqrt (Nat.totient h) := by
    rw [← paperRationalCharacter_pole_sum a I, ← sum_sub_distrib]
    calc
      _ = ‖∑ χ : DirichletCharacter ℂ h, paperRationalCharacterCoefficient a χ *
          (paperFiniteCharacterSum X beta χ.primitiveCharacter -
            (if χ.primitiveCharacter = 1 then I else 0))‖ := by
        congr 1
        apply sum_congr rfl
        intro χ hχ
        ring
      _ ≤ ∑ χ : DirichletCharacter ℂ h, ‖paperRationalCharacterCoefficient a χ *
          (paperFiniteCharacterSum X beta χ.primitiveCharacter -
            (if χ.primitiveCharacter = 1 then I else 0))‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ h, E * ‖paperRationalCharacterCoefficient a χ‖ := by
        apply sum_le_sum
        intro χ hχ
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hPrimitive χ) (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ = E * ∑ χ : DirichletCharacter ℂ h, ‖paperRationalCharacterCoefficient a χ‖ :=
        (mul_sum univ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (paperRationalCharacterCoefficient_norm_sum a) hE
  have hInduction := paperRationalCharacter_total_induction_cost hX beta a
  have hSplit : paperFiniteRationalSum X beta a - paperArcCoefficient h * I =
      (paperFiniteRationalSum X beta a - ∑ χ : DirichletCharacter ℂ h,
        paperRationalCharacterCoefficient a χ * paperFiniteCharacterSum X beta χ.primitiveCharacter) +
      ((∑ χ : DirichletCharacter ℂ h, paperRationalCharacterCoefficient a χ *
        paperFiniteCharacterSum X beta χ.primitiveCharacter) - paperArcCoefficient h * I) := by ring
  rw [hSplit]
  exact (norm_add_le _ _).trans (by linarith only [hInduction, hWeighted])

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperRationalCharacter_error_of_primitive_bounds
