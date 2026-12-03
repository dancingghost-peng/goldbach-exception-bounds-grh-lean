import PaperARationalCharacterActual
import PaperATwistedDirichletFormula
import PaperATwistedZetaFormula
import PaperAPrimitiveErrorNormalization
import GoldbachAudit.PaperAGrh

/-! Actual principal and nonprincipal primitive-character errors, under GRH alone. -/

noncomputable section

open Finset ArithmeticFunction
open scoped BigOperators LSeries.notation
open Classical

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem scaledTwistedMellin_betaX_one (X beta : ℝ) :
    scaledTwistedMellin X (beta * X) 1 = paperContinuousTerm X beta := by
  have hPhase (u : ℝ) : paperTwist (beta * X) u = paperPhase beta (X * u) := by
    unfold paperTwist paperTwistFrequency paperPhase
    apply congrArg Complex.exp
    push_cast
    ring
  rw [scaledTwistedMellin_one]
  unfold paperContinuousTerm
  simp_rw [hPhase]

theorem paperFiniteCharacterSum_one_eq_tsum {X : ℝ} (hX : 0 < X) (beta : ℝ) :
    paperFiniteCharacterSum X beta (1 : DirichletCharacter ℂ 1) =
      ∑' n : ℕ, (Λ n : ℂ) * paperTwistedWeight (beta * X) ((n : ℝ) / X) := by
  rw [paperFiniteCharacterSum_eq_tsum hX]
  apply tsum_congr
  intro n
  have hChi : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    have hn : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hn, map_one]
  simp only [Pi.mul_apply, hChi, one_mul]

theorem paperFinitePrimitive_error_under_grh {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) (beta : ℝ) {q : ℕ} [NeZero q]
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
    have h := norm_twistedZeta_error_le_44_32 hX grh (beta * X)
    rw [scaledTwistedMellin_betaX_one, hBeta, primitive_error_normalization hX0] at h
    exact h
  · simp only [ite_eq_right hχ, sub_zero]
    rw [paperFiniteCharacterSum_eq_tsum hX0]
    have h := norm_twistedDirichlet_sum_le_44_32 hX grh hχ hPrimitive (beta * X)
    rw [hBeta, primitive_error_normalization hX0] at h
    exact h

theorem paperMellinLogBudget_mono_level {q h : ℕ} [NeZero q]
    (hqh : q ≤ h) {T : ℝ} (hT : 0 < T) :
    mellinLogBudget q T ≤ mellinLogBudget h T := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  unfold mellinLogBudget
  have hLog : Real.log ((q : ℝ) * (4 + T)) ≤ Real.log ((h : ℝ) * (4 + T)) :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqh) (by linarith))
  exact add_le_add le_rfl hLog

theorem paperFinitePrimitive_error_le_level {X : ℝ} (hX : 1 ≤ X)
    (grh : PrimitiveDirichletGRH) (beta : ℝ) {h : ℕ} [NeZero h]
    (χ : DirichletCharacter ℂ h) :
    ‖paperFiniteCharacterSum X beta χ.primitiveCharacter -
      (if χ.primitiveCharacter = 1 then paperContinuousTerm X beta else 0)‖ ≤
      (44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|)) *
        mellinLogBudget h (7 * (1 + X * |beta|)) := by
  have hX0 : 0 < X := by linarith
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hχ := paperFinitePrimitive_error_under_grh hX grh beta
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  exact hχ.trans (mul_le_mul_of_nonneg_left
    (paperMellinLogBudget_mono_level (Nat.le_of_dvd (NeZero.pos h) χ.conductor_dvd_level)
      (by positivity)) (by positivity))

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperFinitePrimitive_error_under_grh
#print axioms GoldbachAudit.PaperA.paperFinitePrimitive_error_le_level
