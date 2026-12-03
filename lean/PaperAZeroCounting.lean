import PaperADirichletKernelBounds
import Mathlib.Data.Set.Card

/-!
Local zero counting, with every zero counted with its divisor multiplicity.
The local zero set is proved finite from the genuine positive-kernel sum;
finiteness and a zero-counting estimate are not additional hypotheses.
-/

noncomputable section

open Complex Complex.Hadamard

set_option autoImplicit false

namespace PaperADirichletFoundation

abbrev PaperZeroIndex {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
  divisorZeroIndex₀ (fun w : ℂ => paperCompletedL χ (w + 2)) Set.univ

def paperZeroWindow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Set (PaperZeroIndex χ) :=
  {p | |t - (divisorZeroIndex₀_val p).im| ≤ 1}

theorem zeroKernel_lower_of_abs_le_one {d : ℝ} (hd : |d| ≤ 1) :
    (6 / 13 : ℝ) ≤ (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + d ^ 2) := by
  have hSquare : d ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one d).2 hd
  apply (le_div_iff₀ (by positivity : 0 < (3 / 2 : ℝ) ^ 2 + d ^ 2)).2
  nlinarith

/-- Every finite collection of zeros in a unit height window obeys the
explicit count bound. No finiteness of the entire window is presumed. -/
theorem paperZeroWindow_finset_card_le {q : ℕ} [NeZero q]
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ)
    (s : Finset (PaperZeroIndex χ)) (hs : ∀ p ∈ s, p ∈ paperZeroWindow χ t) :
    (s.card : ℝ) ≤ (13 / 12 : ℝ) * paperUq q t := by
  have hLower : (s.card : ℝ) * (6 / 13 : ℝ) ≤
      (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * I)).re := by
    calc
      _ = ∑ p ∈ s, (6 / 13 : ℝ) := by simp
      _ ≤ ∑ p ∈ s, (3 / 2 : ℝ) /
          ((3 / 2 : ℝ) ^ 2 + (t - (divisorZeroIndex₀_val p).im) ^ 2) :=
        Finset.sum_le_sum (fun p hp => zeroKernel_lower_of_abs_le_one (hs p hp))
      _ ≤ _ := sum_le_hasSum s (fun p _ => by positivity)
        (paperCompletedL_zeroKernel_hasSum grh hχ hPrimitive t)
  have hUpper := paperCompletedL_logDeriv_re_le_half_Uq hχ t
  nlinarith

/-- The local multiplicity-indexed zero window is finite as a consequence
of the proved kernel summability. Infinite windows are thereby excluded. -/
theorem paperZeroWindow_finite {q : ℕ} [NeZero q]
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    (paperZeroWindow χ t).Finite := by
  have hKernel := (paperCompletedL_zeroKernel_hasSum grh hχ hPrimitive t).summable
  have hWindow := hKernel.subtype (paperZeroWindow χ t)
  have hConstant : Summable (fun _ : paperZeroWindow χ t => (6 / 13 : ℝ)) :=
    hWindow.of_nonneg_of_le (fun _ => by norm_num)
      (fun p => zeroKernel_lower_of_abs_le_one p.2)
  let : Finite (paperZeroWindow χ t) :=
    Finite.of_summable_const (by norm_num : (0 : ℝ) < 6 / 13) hConstant
  exact Set.toFinite _

/-- The number of genuine completion zeros in |t-gamma|<=1, with their
divisor multiplicities, is at most thirteen twelfths of the paper budget. -/
theorem paperZeroWindow_ncard_le {q : ℕ} [NeZero q]
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    ((paperZeroWindow χ t).ncard : ℝ) ≤ (13 / 12 : ℝ) * paperUq q t := by
  have hFinite := paperZeroWindow_finite grh hχ hPrimitive t
  rw [Set.ncard_eq_toFinset_card _ hFinite]
  exact paperZeroWindow_finset_card_le grh hχ hPrimitive t hFinite.toFinset
    (fun p hp => hFinite.mem_toFinset.mp hp)

end PaperADirichletFoundation

#check PaperADirichletFoundation.paperZeroWindow_finset_card_le
#print axioms PaperADirichletFoundation.paperZeroWindow_finset_card_le
#check PaperADirichletFoundation.paperZeroWindow_finite
#print axioms PaperADirichletFoundation.paperZeroWindow_finite
#check PaperADirichletFoundation.paperZeroWindow_ncard_le
#print axioms PaperADirichletFoundation.paperZeroWindow_ncard_le
