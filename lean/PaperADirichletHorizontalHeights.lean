import PaperAHeightSelection
import PaperAZeroCounting

/-! Symmetric heights for nonreal Dirichlet characters, without assuming
the zero set of a single character is invariant under conjugation. -/

noncomputable section
open Complex Complex.Hadamard Set
open PaperADirichletFoundation
set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperUq_nearby_le {q : ℕ} [NeZero q] {a t : ℝ} (hAbs : |a| ≤ |t| + 1) :
    paperUq q a ≤ paperUq q t + 1 := by
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hArg : (q : ℝ) * (4 + |a|) ≤ 2 * ((q : ℝ) * (4 + |t|)) := by
    nlinarith [abs_nonneg t]
  have hLog := Real.log_le_log (by positivity : 0 < (q : ℝ) * (4 + |a|)) hArg
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : ((q : ℝ) * (4 + |t|)) ≠ 0)] at hLog
  have hLogTwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  unfold paperUq
  linarith

theorem paperUq_nearby_interval_bounds {q : ℕ} [NeZero q] {a t : ℝ}
    (ht : t ∈ Ioo a (a + 1)) : paperUq q a ≤ paperUq q t + 1 ∧
      paperUq q (a + 1) ≤ paperUq q t + 1 := by
  constructor
  · apply paperUq_nearby_le
    calc
      |a| = |(a - t) + t| := by congr 1; ring
      _ ≤ |a - t| + |t| := abs_add_le _ _
      _ ≤ |t| + 1 := by
        have hSmall : |a - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith
  · apply paperUq_nearby_le
    calc
      |a + 1| = |((a + 1) - t) + t| := by congr 1; ring
      _ ≤ |(a + 1) - t| + |t| := abs_add_le _ _
      _ ≤ |t| + 1 := by
        have hSmall : |(a + 1) - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith

theorem exists_symmetric_dirichlet_separated_height {q : ℕ} [NeZero q]
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) {a : ℝ} (ha : 0 ≤ a) :
    ∃ t ∈ Ioo a (a + 1), ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
      1 / delta ≤ 32 * paperUq q t ∧
      (∀ p : PaperZeroIndex χ, delta ≤ |t - (divisorZeroIndex₀_val p).im|) ∧
      (∀ p : PaperZeroIndex χ, delta ≤ |-t - (divisorZeroIndex₀_val p).im|) := by
  classical
  let sA := (paperZeroWindow_finite grh hχ hPrimitive a).toFinset
  let sB := (paperZeroWindow_finite grh hχ hPrimitive (a + 1)).toFinset
  let sC := (paperZeroWindow_finite grh hχ hPrimitive (-a)).toFinset
  let sD := (paperZeroWindow_finite grh hχ hPrimitive (-(a + 1))).toFinset
  let s := (sA ∪ sB) ∪ (sC ∪ sD)
  let gamma : PaperZeroIndex χ → ℝ := fun p => (divisorZeroIndex₀_val p).im
  let delta : ℝ := 1 / (4 * ((s.card : ℝ) + 1))
  obtain ⟨t, ht, hSeparated⟩ := exists_height_separated_from_finset s (fun p => |gamma p|) a
  have hDelta : 0 < delta := by dsimp [delta]; positivity
  have hDeltaOne : delta ≤ 1 := by
    dsimp [delta]
    apply (div_le_iff₀ (by positivity : 0 < 4 * ((s.card : ℝ) + 1))).2
    have hc : (0 : ℝ) ≤ (s.card : ℝ) := by positivity
    linarith
  have hCount (r : ℝ) :
      (((paperZeroWindow_finite grh hχ hPrimitive r).toFinset.card : ℕ) : ℝ) ≤
        (13 / 12 : ℝ) * paperUq q r := by
    apply paperZeroWindow_finset_card_le grh hχ hPrimitive r
    intro p hp
    exact (paperZeroWindow_finite grh hχ hPrimitive r).mem_toFinset.mp hp
  have hCard : (s.card : ℝ) ≤ (sA.card : ℝ) + sB.card + sC.card + sD.card := by
    have h := (Finset.card_union_le (sA ∪ sB) (sC ∪ sD)).trans
      (Nat.add_le_add (Finset.card_union_le sA sB) (Finset.card_union_le sC sD))
    have h' : (s.card : ℝ) ≤ (sA.card : ℝ) + sB.card + ((sC.card : ℝ) + sD.card) := by
      exact_mod_cast h
    linarith
  have hC : (sC.card : ℝ) ≤ (13 / 12 : ℝ) * paperUq q a := by
    simpa only [sC, paperUq, abs_neg] using hCount (-a)
  have hD : (sD.card : ℝ) ≤ (13 / 12 : ℝ) * paperUq q (a + 1) := by
    simpa only [sD, paperUq, abs_neg] using hCount (-(a + 1))
  have hReciprocal : 1 / delta = 4 * ((s.card : ℝ) + 1) := by dsimp [delta]; field_simp
  have hAbsSep (p : PaperZeroIndex χ) : delta ≤ |t - (|gamma p|)| := by
    by_cases hp : p ∈ s
    · exact hSeparated p hp
    · have hNotA : ¬ |a - (|gamma p|)| ≤ 1 := by
        intro h
        apply hp
        by_cases hGamma : 0 ≤ gamma p
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          apply (paperZeroWindow_finite grh hχ hPrimitive a).mem_toFinset.mpr
          change |a - gamma p| ≤ 1
          simpa only [abs_of_nonneg hGamma] using h
        · apply Finset.mem_union_right
          apply Finset.mem_union_left
          apply (paperZeroWindow_finite grh hχ hPrimitive (-a)).mem_toFinset.mpr
          change |-a - gamma p| ≤ 1
          rw [show -a - gamma p = -(a + gamma p) by ring, abs_neg]
          simpa only [abs_of_neg (lt_of_not_ge hGamma), sub_neg_eq_add] using h
      have hNotB : ¬ |(a + 1) - (|gamma p|)| ≤ 1 := by
        intro h
        apply hp
        by_cases hGamma : 0 ≤ gamma p
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          apply (paperZeroWindow_finite grh hχ hPrimitive (a + 1)).mem_toFinset.mpr
          change |(a + 1) - gamma p| ≤ 1
          simpa only [abs_of_nonneg hGamma] using h
        · apply Finset.mem_union_right
          apply Finset.mem_union_right
          apply (paperZeroWindow_finite grh hχ hPrimitive (-(a + 1))).mem_toFinset.mpr
          change |-(a + 1) - gamma p| ≤ 1
          rw [show -(a + 1) - gamma p = -((a + 1) + gamma p) by ring, abs_neg]
          simpa only [abs_of_neg (lt_of_not_ge hGamma), sub_neg_eq_add] using h
      by_contra hFar
      have hNear : |t - (|gamma p|)| < 1 := (lt_of_not_ge hFar).trans_le hDeltaOne
      obtain ⟨hLo, hHi⟩ := abs_lt.mp hNear
      by_cases hGamma : |gamma p| ≤ a + 1
      · apply hNotA
        apply abs_le.mpr
        constructor <;> linarith [ht.1]
      · apply hNotB
        apply abs_le.mpr
        constructor <;> linarith [ht.2]
  refine ⟨t, ht, delta, hDelta, hDeltaOne, ?_, ?_, ?_⟩
  · rw [hReciprocal]
    obtain ⟨hAnear, hBnear⟩ := paperUq_nearby_interval_bounds (q := q) ht
    have hA := hCount a
    have hB := hCount (a + 1)
    change (sA.card : ℝ) ≤ _ at hA
    change (sB.card : ℝ) ≤ _ at hB
    linarith [paperUq_ge_ten q t]
  · intro p
    have h := abs_abs_sub_abs_le_abs_sub t (gamma p)
    rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)] at h
    exact (hAbsSep p).trans h
  · intro p
    have h := abs_abs_sub_abs_le_abs_sub (-t) (gamma p)
    rw [abs_neg, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)] at h
    exact (hAbsSep p).trans h

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.exists_symmetric_dirichlet_separated_height
#print axioms GoldbachAudit.PaperA.exists_symmetric_dirichlet_separated_height
