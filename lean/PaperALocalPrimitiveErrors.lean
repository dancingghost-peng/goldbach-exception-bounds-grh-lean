import PaperAActualPrimitiveErrors
import PaperALocalDirichletFormula
import PaperALocalZetaFormula

/-! Actual primitive-character errors using only GRH at the relevant conductor. -/

noncomputable section

open Finset ArithmeticFunction
open scoped BigOperators LSeries.notation
open Classical

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperFinitePrimitive_error_under_grh_local {X : ℝ} (hX : 1 ≤ X)
    {q : ℕ} [NeZero q] (grh : ModulusGRH q) (beta : ℝ)
    (χ : DirichletCharacter ℂ q) (hPrimitive : χ.IsPrimitive) :
    ‖paperFiniteCharacterSum X beta χ -
      (if χ = 1 then paperContinuousTerm X beta else 0)‖ ≤
      (44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|)) *
        mellinLogBudget q (7 * (1 + X * |beta|)) := by
  have hX0 : 0 < X := by linarith
  have hBeta : |beta * X| = X * |beta| := by rw [abs_mul, abs_of_pos hX0]; ring
  by_cases hχ : χ = 1
  · subst χ
    have hq : q = 1 := by
      have hp := (DirichletCharacter.isPrimitive_def _).mp hPrimitive
      simpa only [DirichletCharacter.conductor_one] using hp.symm
    subst q
    simp only [ite_true]
    rw [paperFiniteCharacterSum_one_eq_tsum hX0]
    have h := norm_twistedZeta_error_le_44_32_local hX grh (beta * X)
    rw [scaledTwistedMellin_betaX_one, hBeta, primitive_error_normalization hX0] at h
    exact h
  · simp only [ite_eq_right hχ, sub_zero]
    rw [paperFiniteCharacterSum_eq_tsum hX0]
    have h := norm_twistedDirichlet_sum_le_44_32_local hX grh hχ hPrimitive (beta * X)
    rw [hBeta, primitive_error_normalization hX0] at h
    exact h

theorem paperFinitePrimitive_error_le_level_local {X : ℝ} (hX : 1 ≤ X)
    {h : ℕ} [NeZero h] (grh : PrimitiveDirichletGRHUpTo (h : ℝ)) (beta : ℝ)
    (χ : DirichletCharacter ℂ h) :
    ‖paperFiniteCharacterSum X beta χ.primitiveCharacter -
      (if χ.primitiveCharacter = 1 then paperContinuousTerm X beta else 0)‖ ≤
      (44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|)) *
        mellinLogBudget h (7 * (1 + X * |beta|)) := by
  have hX0 : 0 < X := by linarith
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hConductor : χ.conductor ≤ h := Nat.le_of_dvd (NeZero.pos h) χ.conductor_dvd_level
  have hConductorReal : (χ.conductor : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hConductor
  have hχ := paperFinitePrimitive_error_under_grh_local hX
    (PrimitiveDirichletGRHUpTo.modulus grh hConductorReal) beta
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  exact hχ.trans (mul_le_mul_of_nonneg_left
    (paperMellinLogBudget_mono_level hConductor (by positivity)) (by positivity))

end GoldbachAudit.PaperA
