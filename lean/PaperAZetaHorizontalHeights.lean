import PaperAHeightSelection
import PaperAZetaZeroEnumeration

/-!
Symmetric contour heights for the actual zeta completion.  Conjugation
supplies the negative edge with the same separation, and the reciprocal
separation is controlled by U evaluated at the selected height itself.
-/

noncomputable section

open Complex Complex.Hadamard Set
open scoped ComplexConjugate

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem zeta_height_separated_neg {t delta : ℝ}
    (hSeparated : ∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
      delta ≤ |t - (divisorZeroIndex₀_val p).im|) :
    ∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
      delta ≤ |-t - (divisorZeroIndex₀_val p).im| := by
  intro p
  have hZero : PaperAZetaFoundation.paperZetaCompletion
      (conj (divisorZeroIndex₀_val p + 2)) = 0 := by
    rw [PaperAZetaFoundation.paperZetaCompletion_conj,
      PaperAZetaFoundation.paperZetaCompletion_index_eq_zero]
    simp
  obtain ⟨q, hq⟩ := PaperAZetaFoundation.paperZetaCompletion_zero_has_index hZero
  have hIm := congrArg Complex.im hq
  norm_num at hIm
  have h := hSeparated q
  rw [hIm] at h
  have hEq : -t - (divisorZeroIndex₀_val p).im = -(t + (divisorZeroIndex₀_val p).im) := by ring
  rw [hEq, abs_neg]
  simpa only [sub_neg_eq_add] using h

theorem paperUq_one_nearby_le {a t : ℝ} (hAbs : |a| ≤ |t| + 1) :
    PaperADirichletFoundation.paperUq 1 a ≤ PaperADirichletFoundation.paperUq 1 t + 1 := by
  have hArg : 4 + |a| ≤ 2 * (4 + |t|) := by linarith [abs_nonneg t]
  have hLog := Real.log_le_log (by positivity : 0 < 4 + |a|) hArg
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (4 + |t| : ℝ) ≠ 0)] at hLog
  have hLogTwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  simp only [PaperADirichletFoundation.paperUq, Nat.cast_one, one_mul]
  linarith

theorem nearby_unit_interval_Uq_bounds {a t : ℝ} (ht : t ∈ Ioo a (a + 1)) :
    PaperADirichletFoundation.paperUq 1 a ≤ PaperADirichletFoundation.paperUq 1 t + 1 ∧
      PaperADirichletFoundation.paperUq 1 (a + 1) ≤ PaperADirichletFoundation.paperUq 1 t + 1 := by
  constructor
  · apply paperUq_one_nearby_le
    calc
      |a| = |(a - t) + t| := by congr 1; ring
      _ ≤ |a - t| + |t| := abs_add_le _ _
      _ ≤ |t| + 1 := by
        have hSmall : |a - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith
  · apply paperUq_one_nearby_le
    calc
      |a + 1| = |((a + 1) - t) + t| := by congr 1; ring
      _ ≤ |(a + 1) - t| + |t| := abs_add_le _ _
      _ ≤ |t| + 1 := by
        have hSmall : |(a + 1) - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith

/-- One actual height controls both edges of a symmetric rectangle. -/
theorem exists_symmetric_zeta_separated_height
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH) (a : ℝ) :
    ∃ t ∈ Ioo a (a + 1), ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
      1 / delta ≤ 16 * PaperADirichletFoundation.paperUq 1 t ∧
      (∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |t - (divisorZeroIndex₀_val p).im|) ∧
      (∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |-t - (divisorZeroIndex₀_val p).im|) := by
  obtain ⟨t, ht, delta, hDelta, hOne, hReciprocal, hSeparated⟩ := exists_zeta_separated_height grh a
  refine ⟨t, ht, delta, hDelta, hOne, ?_, hSeparated, zeta_height_separated_neg hSeparated⟩
  obtain ⟨hA, hB⟩ := nearby_unit_interval_Uq_bounds ht
  linarith [PaperADirichletFoundation.paperUq_ge_ten 1 t]

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.exists_symmetric_zeta_separated_height
#print axioms GoldbachAudit.PaperA.exists_symmetric_zeta_separated_height
