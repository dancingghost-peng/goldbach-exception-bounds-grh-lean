import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperAZetaSampling

/-!
A constructive finite-pigeonhole height selection.  Its radius is the
reciprocal of four times the number of local zeros plus one.  The actual
zero-counting theorem can then bound the reciprocal radius by U(t).
-/

noncomputable section

open Set

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem exists_height_separated_from_finset {iota : Type*} (s : Finset iota)
    (gamma : iota → ℝ) (a : ℝ) :
    ∃ t ∈ Ioo a (a + 1), ∀ i ∈ s,
      1 / (4 * ((s.card : ℝ) + 1)) ≤ |t - gamma i| := by
  classical
  let m : ℕ := s.card
  let M : ℝ := (m : ℝ) + 1
  let delta : ℝ := 1 / (4 * M)
  let point (j : Fin (m + 1)) : ℝ := a + ((j.val : ℝ) + 1 / 2) / M
  have hM : 0 < M := by dsimp [M]; positivity
  have hPoint (j : Fin (m + 1)) : point j ∈ Ioo a (a + 1) := by
    have hj : (j.val : ℝ) < (m : ℝ) + 1 := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
    dsimp [point]
    constructor
    · have h : 0 < ((j.val : ℝ) + 1 / 2) / M := div_pos (by linarith) hM
      linarith
    · have h : ((j.val : ℝ) + 1 / 2) / M < 1 := by
        apply (div_lt_iff₀ hM).2
        dsimp [M]
        have hjNat : j.val ≤ m := Nat.le_of_lt_succ j.isLt
        have hjReal : (j.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjNat
        linarith
      linarith
  by_contra hExists
  have hAll (j : Fin (m + 1)) : ∃ i : s, |point j - gamma i| < delta := by
    by_contra hNone
    apply hExists
    refine ⟨point j, hPoint j, ?_⟩
    intro i hi
    have hNot : ¬ |point j - gamma i| < delta := fun h => hNone ⟨⟨i, hi⟩, h⟩
    change delta ≤ |point j - gamma i|
    exact le_of_not_gt hNot
  let g (j : Fin (m + 1)) : s := Classical.choose (hAll j)
  have hg (j : Fin (m + 1)) : |point j - gamma (g j)| < delta :=
    Classical.choose_spec (hAll j)
  have hInjective : Function.Injective g := by
    intro i j hEq
    have hgj : |point j - gamma (g i)| < delta := by simpa only [hEq] using hg j
    have hClose : |point i - point j| < 2 * delta := by
      calc
        _ ≤ |point i - gamma (g i)| + |gamma (g i) - point j| := abs_sub_le _ _ _
        _ < delta + delta := add_lt_add (hg i) (by simpa only [abs_sub_comm] using hgj)
        _ = _ := by ring
    have hDiff : point i - point j = ((i.val : ℝ) - (j.val : ℝ)) / M := by
      dsimp [point]
      ring
    rw [hDiff, abs_div, abs_of_pos hM] at hClose
    have hScaled := (div_lt_iff₀ hM).1 hClose
    have hFactor : 2 * delta * M = 1 / 2 := by
      dsimp [delta]
      field_simp
      <;> ring
    rw [hFactor] at hScaled
    apply Fin.ext
    by_contra hi
    rcases lt_or_gt_of_ne hi with hi | hj
    · have hNat : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hi
      have hReal : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hNat
      linarith [(abs_lt.mp hScaled).1]
    · have hNat : j.val + 1 ≤ i.val := Nat.succ_le_of_lt hj
      have hReal : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hNat
      linarith [(abs_lt.mp hScaled).2]
  have hCard := Fintype.card_le_of_injective g hInjective
  have hImpossible : m + 1 ≤ m := by simpa only [Fintype.card_fin, Fintype.card_coe] using hCard
  omega

/-- Actual zeta zeros admit a separated height in every unit interval.
The reciprocal separation is bounded by the already proved U budgets. -/
theorem exists_zeta_separated_height
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH) (a : ℝ) :
    ∃ t ∈ Ioo a (a + 1), ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
      1 / delta ≤ 5 * (PaperADirichletFoundation.paperUq 1 a +
        PaperADirichletFoundation.paperUq 1 (a + 1)) ∧
      ∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |t - (Complex.Hadamard.divisorZeroIndex₀_val p).im| := by
  classical
  let sA := (PaperAZetaFoundation.paperZetaZeroWindow_finite grh a).toFinset
  let sB := (PaperAZetaFoundation.paperZetaZeroWindow_finite grh (a + 1)).toFinset
  let s := sA ∪ sB
  let gamma : PaperAZetaFoundation.PaperZetaZeroIndex → ℝ :=
    fun p => (Complex.Hadamard.divisorZeroIndex₀_val p).im
  let delta : ℝ := 1 / (4 * ((s.card : ℝ) + 1))
  obtain ⟨t, ht, hSeparated⟩ := exists_height_separated_from_finset s gamma a
  have hDelta : 0 < delta := by dsimp [delta]; positivity
  have hDeltaOne : delta ≤ 1 := by
    dsimp [delta]
    apply (div_le_iff₀ (by positivity : 0 < 4 * ((s.card : ℝ) + 1))).2
    have hCard : (0 : ℝ) ≤ (s.card : ℝ) := by positivity
    linarith
  have hA : (sA.card : ℝ) ≤ (13 / 12 : ℝ) * PaperADirichletFoundation.paperUq 1 a := by
    apply PaperAZetaFoundation.paperZetaZeroWindow_finset_card_le grh a
    intro p hp
    exact (PaperAZetaFoundation.paperZetaZeroWindow_finite grh a).mem_toFinset.mp hp
  have hB : (sB.card : ℝ) ≤ (13 / 12 : ℝ) * PaperADirichletFoundation.paperUq 1 (a + 1) := by
    apply PaperAZetaFoundation.paperZetaZeroWindow_finset_card_le grh (a + 1)
    intro p hp
    exact (PaperAZetaFoundation.paperZetaZeroWindow_finite grh (a + 1)).mem_toFinset.mp hp
  have hUnion : (s.card : ℝ) ≤ (sA.card : ℝ) + (sB.card : ℝ) := by
    exact_mod_cast Finset.card_union_le sA sB
  have hReciprocal : 1 / delta = 4 * ((s.card : ℝ) + 1) := by dsimp [delta]; field_simp
  refine ⟨t, ht, delta, hDelta, hDeltaOne, ?_, ?_⟩
  · rw [hReciprocal]
    linarith [PaperADirichletFoundation.paperUq_ge_ten 1 a,
      PaperADirichletFoundation.paperUq_ge_ten 1 (a + 1)]
  · intro p
    by_cases hp : p ∈ s
    · exact hSeparated p hp
    · have hNotA : ¬ |a - gamma p| ≤ 1 := by
        intro h
        apply hp
        exact Finset.mem_union_left sB
          ((PaperAZetaFoundation.paperZetaZeroWindow_finite grh a).mem_toFinset.mpr h)
      have hNotB : ¬ |(a + 1) - gamma p| ≤ 1 := by
        intro h
        apply hp
        exact Finset.mem_union_right sA
          ((PaperAZetaFoundation.paperZetaZeroWindow_finite grh (a + 1)).mem_toFinset.mpr h)
      by_contra hFar
      have hNear : |t - gamma p| < 1 := (lt_of_not_ge hFar).trans_le hDeltaOne
      obtain ⟨hLo, hHi⟩ := abs_lt.mp hNear
      by_cases hGamma : gamma p ≤ a + 1
      · apply hNotA
        apply abs_le.mpr
        constructor <;> linarith [ht.1]
      · apply hNotB
        apply abs_le.mpr
        constructor <;> linarith [ht.2]

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.exists_height_separated_from_finset
#print axioms GoldbachAudit.PaperA.exists_height_separated_from_finset
#check GoldbachAudit.PaperA.exists_zeta_separated_height
#print axioms GoldbachAudit.PaperA.exists_zeta_separated_height
