import PaperATwistedContourBase
import PaperATwistedMellinBounds

/-! The actual scaled zero sums, including absolute convergence. -/

noncomputable section
open MeasureTheory Complex Complex.Hadamard
open PaperADirichletFoundation
set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem norm_scaledTwistedMellin_critical {X : ℝ} (hX : 0 < X) (B : ℝ)
    {rho : ℂ} (hRe : rho.re = 1 / 2) :
    ‖scaledTwistedMellin X B rho‖ = Real.sqrt X * ‖paperTwistedMellin B rho‖ := by
  rw [norm_scaledTwistedMellin hX, hRe, ← Real.sqrt_eq_rpow]

theorem scaledTwistedMellin_zero_bound_of_raw {iota : Type*} {X B : ℝ} (hX : 0 < X)
    (rho : iota → ℂ) (hRe : ∀ p, (rho p).re = 1 / 2) {D b : ℝ}
    (hSummable : Summable (fun p => ‖paperTwistedMellin B (rho p)‖))
    (hBudget : (∑' p, ‖paperTwistedMellin B (rho p)‖) ≤ 44 * Real.sqrt D * b) :
    Summable (fun p => ‖scaledTwistedMellin X B (rho p)‖) ∧
      (∑' p, ‖scaledTwistedMellin X B (rho p)‖) ≤ 44 * Real.sqrt (X * D) * b := by
  have hNorm (p : iota) := norm_scaledTwistedMellin_critical hX B (hRe p)
  constructor
  · exact (hSummable.mul_left (Real.sqrt X)).congr (fun p => (hNorm p).symm)
  · calc
      _ = Real.sqrt X * ∑' p, ‖paperTwistedMellin B (rho p)‖ := by
        simp_rw [hNorm]
        exact tsum_mul_left
      _ ≤ Real.sqrt X * (44 * Real.sqrt D * b) :=
        mul_le_mul_of_nonneg_left hBudget (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_mul hX.le]; ring

theorem scaledTwistedMellin_nonprincipal_zero_norm_bound {q : ℕ} [NeZero q]
    {X : ℝ} (hX : 0 < X) (grh : PrimitiveDirichletGRH)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    Summable (fun p : PaperZeroIndex χ => ‖scaledTwistedMellin X B (dirichletZeroPoint χ p)‖) ∧
      (∑' p : PaperZeroIndex χ, ‖scaledTwistedMellin X B (dirichletZeroPoint χ p)‖) ≤
        44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget q (7 * (1 + |B|)) := by
  have hRaw := paperTwistedMellin_nonprincipal_zero_sum_le44 grh hχ hPrimitive B
  exact scaledTwistedMellin_zero_bound_of_raw hX (dirichletZeroPoint χ)
    (fun p => paperCompletedL_zero_re_eq_half grh hχ hPrimitive (paperCompletedL_index_eq_zero hχ p))
    hRaw.1 hRaw.2

theorem norm_scaledTwistedMellin_nonprincipal_zero_tsum_le {q : ℕ} [NeZero q]
    {X : ℝ} (hX : 0 < X) (grh : PrimitiveDirichletGRH)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (B : ℝ) :
    ‖∑' p : PaperZeroIndex χ, scaledTwistedMellin X B (dirichletZeroPoint χ p)‖ ≤
      44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget q (7 * (1 + |B|)) := by
  have h := scaledTwistedMellin_nonprincipal_zero_norm_bound hX grh hχ hPrimitive B
  exact (norm_tsum_le_tsum_norm h.1).trans h.2

theorem scaledTwistedMellin_zeta_zero_norm_bound {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) (B : ℝ) :
    Summable (fun p : PaperAZetaFoundation.PaperZetaZeroIndex =>
      ‖scaledTwistedMellin X B (divisorZeroIndex₀_val p + 2)‖) ∧
      (∑' p : PaperAZetaFoundation.PaperZetaZeroIndex,
        ‖scaledTwistedMellin X B (divisorZeroIndex₀_val p + 2)‖) ≤
        44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget 1 (7 * (1 + |B|)) := by
  have hRaw := paperTwistedMellin_zeta_zero_sum_le44 grh B
  exact scaledTwistedMellin_zero_bound_of_raw hX (fun p => divisorZeroIndex₀_val p + 2)
    (fun p => PaperAZetaFoundation.paperZetaCompletion_zero_re_eq_half grh
      (PaperAZetaFoundation.paperZetaCompletion_index_eq_zero p)) hRaw.1 hRaw.2

theorem norm_scaledTwistedMellin_zeta_zero_tsum_le {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) (B : ℝ) :
    ‖∑' p : PaperAZetaFoundation.PaperZetaZeroIndex,
      scaledTwistedMellin X B (divisorZeroIndex₀_val p + 2)‖ ≤
        44 * Real.sqrt (X * (1 + |B|)) * mellinLogBudget 1 (7 * (1 + |B|)) := by
  have h := scaledTwistedMellin_zeta_zero_norm_bound hX grh B
  exact (norm_tsum_le_tsum_norm h.1).trans h.2

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.scaledTwistedMellin_nonprincipal_zero_norm_bound
#print axioms GoldbachAudit.PaperA.scaledTwistedMellin_nonprincipal_zero_norm_bound
#check GoldbachAudit.PaperA.scaledTwistedMellin_zeta_zero_norm_bound
#print axioms GoldbachAudit.PaperA.scaledTwistedMellin_zeta_zero_norm_bound
