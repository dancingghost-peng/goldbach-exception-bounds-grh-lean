import PaperALocalGRH
import PaperAZeroKernel
import PaperADirichletLogDerivDifference
import PaperADirichletKernelBounds
import PaperAZeroCounting
import PaperADirichletHorizontalHeights
import PaperADirichletHorizontalLogDeriv
import PaperAFTCSampling

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open Complex Complex.Hadamard MeasureTheory Set Filter Finset
open PaperADirichletFoundation PaperAZetaFoundation
open scoped Topology BigOperators

namespace PaperADirichletFoundation

theorem paperCompletedL_zeroKernel_hasSum_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    HasSum (fun p : Complex.Hadamard.divisorZeroIndex₀
        (fun w : ℂ => paperCompletedL χ (w + 2)) Set.univ =>
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 +
        (t - (Complex.Hadamard.divisorZeroIndex₀_val p).im) ^ 2))
      (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)).re := by
  let g : ℂ → ℂ := fun w => paperCompletedL χ (w + 2)
  let rho : Complex.Hadamard.divisorZeroIndex₀ g Set.univ → ℂ :=
    fun p => Complex.Hadamard.divisorZeroIndex₀_val p + 2
  have hg : Differentiable ℂ g :=
    (paperCompletedL_differentiable hχ).comp (by fun_prop)
  have hRho : ∀ p, (rho p).re = 1 / 2 := by
    intro p
    exact paperCompletedL_zero_re_eq_half_local grh hχ hPrimitive (indexedZero_eq_zero hg p)
  obtain ⟨B, hB⟩ := paperCompletedL_hasSum_logDeriv hχ hPrimitive
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, paperCompletedL χ z ≠ 0 →
      HasSum (fun p : Complex.Hadamard.divisorZeroIndex₀ g Set.univ =>
        1 / (z - rho p) + 1 / (rho p - 2)) (logDeriv (paperCompletedL χ) z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, add_sub_cancel_right] using hB z hz
  have hCritical : ∀ u : ℝ,
      paperCompletedL χ ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) ≠ 0 →
      (logDeriv (paperCompletedL χ) ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)).re = 0 := by
    intro u hu
    exact paperCompletedL_logDeriv_re_zero hχ hPrimitive (by simp) hu
  have hKernel := zeroKernel_hasSum_of_logDerivExpansion
    (paperCompletedL_differentiable hχ) (paperCompletedL_nontrivial χ)
    rho hRho hExpansion hCritical t
    (paperCompletedL_ne_zero_of_one_lt_re χ (by simp))
  simpa [rho] using hKernel

end PaperADirichletFoundation

namespace PaperADirichletFoundation

theorem paperCompletedL_logDeriv_difference_le_seven_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    ‖logDeriv (paperCompletedL χ) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) -
      logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      7 * (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)).re := by
  let g : ℂ → ℂ := fun w => paperCompletedL χ (w + 2)
  let rho : divisorZeroIndex₀ g Set.univ → ℂ := fun p => divisorZeroIndex₀_val p + 2
  have hg : Differentiable ℂ g :=
    (paperCompletedL_differentiable hχ).comp (by fun_prop)
  have hRho : ∀ p, (rho p).re = 1 / 2 := by
    intro p
    exact paperCompletedL_zero_re_eq_half_local grh hχ hPrimitive (indexedZero_eq_zero hg p)
  obtain ⟨B, hB⟩ := paperCompletedL_hasSum_logDeriv hχ hPrimitive
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, paperCompletedL χ z ≠ 0 →
      HasSum (fun p : divisorZeroIndex₀ g Set.univ =>
        1 / (z - rho p) + 1 / (rho p - 2)) (logDeriv (paperCompletedL χ) z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, add_sub_cancel_right] using hB z hz
  have hLeft : paperCompletedL χ ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro hz
    have hRe := paperCompletedL_zero_re_eq_half_local grh hχ hPrimitive hz
    norm_num at hRe
  have hRight : paperCompletedL χ ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    paperCompletedL_ne_zero_of_one_lt_re χ (by simp)
  have hKernel : HasSum (fun p : divisorZeroIndex₀ g Set.univ =>
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - (rho p).im) ^ 2))
      (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)).re := by
    simpa [rho] using paperCompletedL_zeroKernel_hasSum_local grh hχ hPrimitive t
  exact logDeriv_difference_le_seven_of_kernel rho hRho hExpansion t hLeft hRight hKernel

end PaperADirichletFoundation

namespace PaperADirichletFoundation

theorem norm_LFunction_logDeriv_quarter_le_five_Uq_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    ‖logDeriv (DirichletCharacter.LFunction χ) ((1 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      5 * paperUq q t := by
  let sLeft : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  let sRight : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hLeftRe : 0 < sLeft.re := by dsimp [sLeft]; norm_num
  have hRightRe : 0 < sRight.re := by dsimp [sRight]; norm_num
  have hCompletedLeft : paperCompletedL χ sLeft ≠ 0 := by
    intro hz
    have hRe := paperCompletedL_zero_re_eq_half_local grh hχ hPrimitive hz
    norm_num [sLeft] at hRe
  have hLLeft : DirichletCharacter.LFunction χ sLeft ≠ 0 := by
    intro hz
    exact hCompletedLeft ((paperCompletedL_zero_iff χ hLeftRe).2 hz)
  have hLRight : DirichletCharacter.LFunction χ sRight ≠ 0 := by
    intro hz
    exact paperCompletedL_ne_zero_of_one_lt_re χ (by dsimp [sRight]; norm_num)
      ((paperCompletedL_zero_iff χ hRightRe).2 hz)
  have hLeftExpansion := paperCompletedL_logDeriv_eq hχ hLeftRe hLLeft
  have hRightExpansion := paperCompletedL_logDeriv_eq hχ hRightRe hLRight
  have hCancel : logDeriv (DirichletCharacter.LFunction χ) sLeft =
      (logDeriv (paperCompletedL χ) sLeft - logDeriv (paperCompletedL χ) sRight) +
        logDeriv (DirichletCharacter.LFunction χ) sRight +
          (digamma ((sRight + completedParity χ) / 2) -
            digamma ((sLeft + completedParity χ) / 2)) / 2 := by
    rw [hLeftExpansion, hRightExpansion]
    ring
  have hCompletionDiff :
      ‖logDeriv (paperCompletedL χ) sLeft - logDeriv (paperCompletedL χ) sRight‖ ≤
        7 * (paperUq q t / 2) :=
    (paperCompletedL_logDeriv_difference_le_seven_local grh hχ hPrimitive t).trans
      (mul_le_mul_of_nonneg_left (paperCompletedL_logDeriv_re_le_half_Uq hχ t)
        (by norm_num))
  have hEuler : ‖logDeriv (DirichletCharacter.LFunction χ) sRight‖ ≤ 2 :=
    norm_LFunction_logDeriv_le_two χ (by dsimp [sRight]; norm_num)
  have hPsi : ‖(digamma ((sRight + completedParity χ) / 2) -
      digamma ((sLeft + completedParity χ) / 2)) / 2‖ ≤ 4 := by
    have h := norm_digamma_parity_quarter_difference_le_eight χ t
    rw [norm_div]
    norm_num
    dsimp [sRight, sLeft]
    linarith
  change ‖logDeriv (DirichletCharacter.LFunction χ) sLeft‖ ≤ _
  rw [hCancel]
  calc
    _ ≤ (‖logDeriv (paperCompletedL χ) sLeft - logDeriv (paperCompletedL χ) sRight‖ +
        ‖logDeriv (DirichletCharacter.LFunction χ) sRight‖) +
        ‖(digamma ((sRight + completedParity χ) / 2) -
          digamma ((sLeft + completedParity χ) / 2)) / 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (7 * (paperUq q t / 2) + 2) + 4 :=
      add_le_add (add_le_add hCompletionDiff hEuler) hPsi
    _ ≤ 5 * paperUq q t := by linarith [paperUq_ge_ten q t]

end PaperADirichletFoundation

namespace PaperADirichletFoundation

theorem paperCompletedL_zeroKernel_le_half_Uq_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    (∑' p : divisorZeroIndex₀ (fun w : ℂ => paperCompletedL χ (w + 2)) Set.univ,
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - (divisorZeroIndex₀_val p).im) ^ 2)) ≤
      paperUq q t / 2 := by
  rw [(paperCompletedL_zeroKernel_hasSum_local grh hχ hPrimitive t).tsum_eq]
  exact paperCompletedL_logDeriv_re_le_half_Uq hχ t

end PaperADirichletFoundation

namespace PaperADirichletFoundation

theorem paperZeroWindow_finset_card_le_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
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
        (paperCompletedL_zeroKernel_hasSum_local grh hχ hPrimitive t)
  have hUpper := paperCompletedL_logDeriv_re_le_half_Uq hχ t
  nlinarith

end PaperADirichletFoundation

namespace PaperADirichletFoundation

theorem paperZeroWindow_finite_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    (paperZeroWindow χ t).Finite := by
  have hKernel := (paperCompletedL_zeroKernel_hasSum_local grh hχ hPrimitive t).summable
  have hWindow := hKernel.subtype (paperZeroWindow χ t)
  have hConstant : Summable (fun _ : paperZeroWindow χ t => (6 / 13 : ℝ)) :=
    hWindow.of_nonneg_of_le (fun _ => by norm_num)
      (fun p => zeroKernel_lower_of_abs_le_one p.2)
  let : Finite (paperZeroWindow χ t) :=
    Finite.of_summable_const (by norm_num : (0 : ℝ) < 6 / 13) hConstant
  exact Set.toFinite _

end PaperADirichletFoundation

namespace PaperADirichletFoundation

theorem paperZeroWindow_ncard_le_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    ((paperZeroWindow χ t).ncard : ℝ) ≤ (13 / 12 : ℝ) * paperUq q t := by
  have hFinite := paperZeroWindow_finite_local grh hχ hPrimitive t
  rw [Set.ncard_eq_toFinset_card _ hFinite]
  exact paperZeroWindow_finset_card_le_local grh hχ hPrimitive t hFinite.toFinset
    (fun p hp => hFinite.mem_toFinset.mp hp)

end PaperADirichletFoundation

namespace GoldbachAudit.PaperA

theorem exists_symmetric_dirichlet_separated_height_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) {a : ℝ} (ha : 0 ≤ a) :
    ∃ t ∈ Ioo a (a + 1), ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
      1 / delta ≤ 32 * paperUq q t ∧
      (∀ p : PaperZeroIndex χ, delta ≤ |t - (divisorZeroIndex₀_val p).im|) ∧
      (∀ p : PaperZeroIndex χ, delta ≤ |-t - (divisorZeroIndex₀_val p).im|) := by
  classical
  let sA := (paperZeroWindow_finite_local grh hχ hPrimitive a).toFinset
  let sB := (paperZeroWindow_finite_local grh hχ hPrimitive (a + 1)).toFinset
  let sC := (paperZeroWindow_finite_local grh hχ hPrimitive (-a)).toFinset
  let sD := (paperZeroWindow_finite_local grh hχ hPrimitive (-(a + 1))).toFinset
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
      (((paperZeroWindow_finite_local grh hχ hPrimitive r).toFinset.card : ℕ) : ℝ) ≤
        (13 / 12 : ℝ) * paperUq q r := by
    apply paperZeroWindow_finset_card_le_local grh hχ hPrimitive r
    intro p hp
    exact (paperZeroWindow_finite_local grh hχ hPrimitive r).mem_toFinset.mp hp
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
          apply (paperZeroWindow_finite_local grh hχ hPrimitive a).mem_toFinset.mpr
          change |a - gamma p| ≤ 1
          simpa only [abs_of_nonneg hGamma] using h
        · apply Finset.mem_union_right
          apply Finset.mem_union_left
          apply (paperZeroWindow_finite_local grh hχ hPrimitive (-a)).mem_toFinset.mpr
          change |-a - gamma p| ≤ 1
          rw [show -a - gamma p = -(a + gamma p) by ring, abs_neg]
          simpa only [abs_of_neg (lt_of_not_ge hGamma), sub_neg_eq_add] using h
      have hNotB : ¬ |(a + 1) - (|gamma p|)| ≤ 1 := by
        intro h
        apply hp
        by_cases hGamma : 0 ≤ gamma p
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          apply (paperZeroWindow_finite_local grh hχ hPrimitive (a + 1)).mem_toFinset.mpr
          change |(a + 1) - gamma p| ≤ 1
          simpa only [abs_of_nonneg hGamma] using h
        · apply Finset.mem_union_right
          apply Finset.mem_union_right
          apply (paperZeroWindow_finite_local grh hχ hPrimitive (-(a + 1))).mem_toFinset.mpr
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

namespace GoldbachAudit.PaperA

theorem paperCompletedL_horizontal_difference_le_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive)
    {sigma t delta : ℝ} (hLo : 1 / 4 ≤ sigma) (hHi : sigma ≤ 2)
    (hDelta : 0 < delta) (hDeltaOne : delta ≤ 1)
    (hSeparated : ∀ p : PaperZeroIndex χ, delta ≤ |t - (divisorZeroIndex₀_val p).im|) :
    ‖logDeriv (paperCompletedL χ) ((sigma : ℂ) + (t : ℂ) * I) -
      logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 2 * paperUq q t / delta := by
  let rho : PaperZeroIndex χ → ℂ := dirichletZeroPoint χ
  have hRho (p) : (rho p).re = 1 / 2 :=
    paperCompletedL_zero_re_eq_half_local grh hχ hPrimitive (paperCompletedL_index_eq_zero hχ p)
  obtain ⟨B, hB⟩ := paperCompletedL_hasSum_logDeriv hχ hPrimitive
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, paperCompletedL χ z ≠ 0 →
      HasSum (fun p : PaperZeroIndex χ => 1 / (z - rho p) + 1 / (rho p - 2))
        (logDeriv (paperCompletedL χ) z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, dirichletZeroPoint, add_sub_cancel_right] using hB z hz
  have hKernel : HasSum (fun p => (3 / 2 : ℝ) /
      ((3 / 2 : ℝ) ^ 2 + (t - (rho p).im) ^ 2))
      (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * I)).re := by
    simpa [rho, dirichletZeroPoint] using paperCompletedL_zeroKernel_hasSum_local grh hχ hPrimitive t
  have h := logDeriv_strip_difference_le_kernel rho hRho hExpansion hLo hHi hDelta hDeltaOne t
    (by simpa [rho, dirichletZeroPoint] using hSeparated)
    (paperCompletedL_ne_zero_of_height_separated hχ hDelta hSeparated)
    (paperCompletedL_ne_zero_of_one_lt_re χ (by norm_num)) hKernel
  calc
    _ ≤ (4 / delta) * (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * I)).re := h
    _ ≤ (4 / delta) * (paperUq q t / 2) :=
      mul_le_mul_of_nonneg_left (paperCompletedL_logDeriv_re_le_half_Uq hχ t) (by positivity)
    _ = _ := by ring

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

theorem exists_horizontal_dirichlet_logDeriv_bound_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q)) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ sigma t delta : ℝ,
      1 / 4 ≤ sigma → sigma ≤ 2 → 0 < delta → delta ≤ 1 →
      (∀ p : PaperZeroIndex χ, delta ≤ |t - (divisorZeroIndex₀_val p).im|) →
      ‖logDeriv (DirichletCharacter.LFunction χ) ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        2 * paperUq q t / delta + C * Real.log (|t| + 2) + 2 := by
  obtain ⟨C, hC, hPsi⟩ := Complex.exists_norm_digamma_le_log
    (a := (1 / 8 : ℝ)) (b := (3 / 2 : ℝ)) (by norm_num)
  obtain ⟨k, hk, hK⟩ := completedParity_nat χ
  have hkLo : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hkHi : (k : ℝ) ≤ 1 := by rcases hk with hk | hk <;> simp [hk]
  refine ⟨C, hC, ?_⟩
  intro sigma t delta hLo hHi hDelta hDeltaOne hSeparated
  let s : ℂ := (sigma : ℂ) + (t : ℂ) * I
  let s0 : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hsRe : 0 < s.re := by dsimp [s]; norm_num; linarith
  have hPhi : paperCompletedL χ s ≠ 0 := paperCompletedL_ne_zero_of_height_separated hχ hDelta hSeparated
  have hL : DirichletCharacter.LFunction χ s ≠ 0 := by
    intro hz
    exact hPhi ((paperCompletedL_zero_iff χ hsRe).2 hz)
  have hL0 : DirichletCharacter.LFunction χ s0 ≠ 0 := by
    intro hz
    exact paperCompletedL_ne_zero_of_one_lt_re χ (by dsimp [s0]; norm_num)
      ((paperCompletedL_zero_iff χ (by dsimp [s0]; norm_num)).2 hz)
  have hLeft := paperCompletedL_logDeriv_eq hχ hsRe hL
  have hRight := paperCompletedL_logDeriv_eq hχ (s := s0) (by dsimp [s0]; norm_num) hL0
  have hCancel : logDeriv (DirichletCharacter.LFunction χ) s =
      (logDeriv (paperCompletedL χ) s - logDeriv (paperCompletedL χ) s0) +
        logDeriv (DirichletCharacter.LFunction χ) s0 +
          (digamma ((s0 + completedParity χ) / 2) -
            digamma ((s + completedParity χ) / 2)) / 2 := by
    rw [hLeft, hRight]
    ring
  have hDifference := paperCompletedL_horizontal_difference_le_local grh hχ hPrimitive
    hLo hHi hDelta hDeltaOne hSeparated
  have hEuler : ‖logDeriv (DirichletCharacter.LFunction χ) s0‖ ≤ 2 :=
    norm_LFunction_logDeriv_le_two χ (by dsimp [s0]; norm_num)
  have hPsiBound {w : ℂ} (hReLo : 1 / 4 ≤ w.re) (hReHi : w.re ≤ 2) (hIm : w.im = t) :
      ‖digamma ((w + completedParity χ) / 2)‖ ≤ C * Real.log (|t| + 2) := by
    have hReal : ((w + completedParity χ) / 2).re = (w.re + (k : ℝ)) / 2 := by simp [hK]
    have hImag : ((w + completedParity χ) / 2).im = w.im / 2 := by simp [hK]
    have h := hPsi ((w + completedParity χ) / 2)
      (by rw [hReal]; linarith) (by rw [hReal]; linarith)
    calc
      _ ≤ C * Real.log (|((w + completedParity χ) / 2).im| + 2) := h
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.log_le_log (by positivity)
        rw [hImag, hIm, abs_div]
        norm_num
  have hPsiS : ‖digamma ((s + completedParity χ) / 2)‖ ≤ C * Real.log (|t| + 2) :=
    hPsiBound (by dsimp [s]; simpa using hLo) (by dsimp [s]; simpa using hHi) (by simp [s])
  have hPsiS0 : ‖digamma ((s0 + completedParity χ) / 2)‖ ≤ C * Real.log (|t| + 2) :=
    hPsiBound (by dsimp [s0]; norm_num) (by dsimp [s0]; norm_num) (by simp [s0])
  have hPsiDiff : ‖(digamma ((s0 + completedParity χ) / 2) -
      digamma ((s + completedParity χ) / 2)) / 2‖ ≤ C * Real.log (|t| + 2) := by
    rw [norm_div]
    norm_num
    have h := norm_sub_le (digamma ((s0 + completedParity χ) / 2))
      (digamma ((s + completedParity χ) / 2))
    linarith
  change ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ _
  rw [hCancel]
  calc
    _ ≤ (‖logDeriv (paperCompletedL χ) s - logDeriv (paperCompletedL χ) s0‖ +
        ‖logDeriv (DirichletCharacter.LFunction χ) s0‖) +
        ‖(digamma ((s0 + completedParity χ) / 2) -
          digamma ((s + completedParity χ) / 2)) / 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by dsimp [s, s0] at *; linarith

end GoldbachAudit.PaperA

namespace PaperAFTCSampling

theorem paperZeroSampling_le_local {q : ℕ} [NeZero q]
    (grh : (GoldbachAudit.PaperA.ModulusGRH q))
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive)
    {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hWeighted : Integrable (fun t => PaperADirichletFoundation.paperUq q t *
      (‖F t‖ + ‖deriv F t‖))) :
    Summable (fun p : PaperADirichletFoundation.PaperZeroIndex χ =>
      ‖F (Complex.Hadamard.divisorZeroIndex₀_val p).im‖) ∧
      (∑' p : PaperADirichletFoundation.PaperZeroIndex χ,
        ‖F (Complex.Hadamard.divisorZeroIndex₀_val p).im‖) ≤
      (13 / 24 : ℝ) * ∫ t : ℝ, PaperADirichletFoundation.paperUq q t *
        (‖F t‖ + ‖deriv F t‖) := by
  have h := sampled_norm_sum_le_of_overlap
    (fun p : PaperADirichletFoundation.PaperZeroIndex χ =>
      (Complex.Hadamard.divisorZeroIndex₀_val p).im)
    (fun t => (13 / 12 : ℝ) * PaperADirichletFoundation.paperUq q t) hF
    (fun t s hs => PaperADirichletFoundation.paperZeroWindow_finset_card_le_local
      grh hχ hPrimitive t s hs)
    (by simpa only [mul_assoc] using hWeighted.const_mul (13 / 12 : ℝ))
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp only [mul_assoc, integral_const_mul]
  ring

end PaperAFTCSampling
