import PaperALocalGRH
import PaperAZetaKernel
import PaperAZetaSampling
import PaperAHeightSelection
import PaperAZetaHorizontalHeights
import PaperAHorizontalLogDeriv

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open Complex Complex.Hadamard MeasureTheory Set Filter Finset
open PaperADirichletFoundation PaperAZetaFoundation
open scoped Topology BigOperators

namespace PaperAZetaFoundation

theorem paperZetaCompletion_zeroKernel_hasSum_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (t : ℝ) :
    HasSum (fun p : divisorZeroIndex₀ (fun w : ℂ => paperZetaCompletion (w + 2)) univ =>
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - (divisorZeroIndex₀_val p).im) ^ 2))
      (logDeriv paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := by
  let g : ℂ → ℂ := fun w => paperZetaCompletion (w + 2)
  let rho : divisorZeroIndex₀ g univ → ℂ := fun p => divisorZeroIndex₀_val p + 2
  have hg : Differentiable ℂ g := paperZetaCompletion_differentiable.comp (by fun_prop)
  have hRho : ∀ p, (rho p).re = 1 / 2 := by
    intro p
    exact paperZetaCompletion_zero_re_eq_half_local grh (indexedZero_eq_zero hg p)
  obtain ⟨B, hB⟩ := paperZetaCompletion_hasSum_logDeriv
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, paperZetaCompletion z ≠ 0 →
      HasSum (fun p : divisorZeroIndex₀ g univ =>
        1 / (z - rho p) + 1 / (rho p - 2)) (logDeriv paperZetaCompletion z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, add_sub_cancel_right] using hB z hz
  have hCritical : ∀ u : ℝ,
      paperZetaCompletion ((1 / 2 : ℂ) + (u : ℂ) * I) ≠ 0 →
      (logDeriv paperZetaCompletion ((1 / 2 : ℂ) + (u : ℂ) * I)).re = 0 := by
    intro u hu
    exact paperZetaCompletion_logDeriv_re_zero (by simp) hu
  have hKernel := zeroKernel_hasSum_of_logDerivExpansion paperZetaCompletion_differentiable
    paperZetaCompletion_nontrivial rho hRho hExpansion hCritical t
    (paperZetaCompletion_ne_zero_of_one_le_re (by simp))
  simpa [rho] using hKernel

end PaperAZetaFoundation

namespace PaperAZetaFoundation

theorem paperZetaCompletion_zeroKernel_le_half_U_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (t : ℝ) :
    (∑' p : divisorZeroIndex₀ (fun w : ℂ => paperZetaCompletion (w + 2)) univ,
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - (divisorZeroIndex₀_val p).im) ^ 2)) ≤
      (10 + Real.log (4 + |t|)) / 2 := by
  rw [(paperZetaCompletion_zeroKernel_hasSum_local grh t).tsum_eq]
  simpa only [paperUq, Nat.cast_one, one_mul] using
    paperZetaCompletion_logDeriv_re_le_half_U t

end PaperAZetaFoundation

namespace PaperAZetaFoundation

theorem paperZetaCompletion_logDeriv_difference_le_seven_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (t : ℝ) :
    ‖logDeriv paperZetaCompletion ((1 / 4 : ℂ) + (t : ℂ) * I) -
      logDeriv paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)‖ ≤
      7 * (logDeriv paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := by
  let g : ℂ → ℂ := fun w => paperZetaCompletion (w + 2)
  let rho : divisorZeroIndex₀ g univ → ℂ := fun p => divisorZeroIndex₀_val p + 2
  have hg : Differentiable ℂ g := paperZetaCompletion_differentiable.comp (by fun_prop)
  have hRho : ∀ p, (rho p).re = 1 / 2 := by
    intro p
    exact paperZetaCompletion_zero_re_eq_half_local grh (indexedZero_eq_zero hg p)
  obtain ⟨B, hB⟩ := paperZetaCompletion_hasSum_logDeriv
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, paperZetaCompletion z ≠ 0 →
      HasSum (fun p : divisorZeroIndex₀ g univ =>
        1 / (z - rho p) + 1 / (rho p - 2)) (logDeriv paperZetaCompletion z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, add_sub_cancel_right] using hB z hz
  have hLeft : paperZetaCompletion ((1 / 4 : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro hz
    have hRe := paperZetaCompletion_zero_re_eq_half_local grh hz
    norm_num at hRe
  have hRight : paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
    paperZetaCompletion_ne_zero_of_one_le_re (by simp)
  have hKernel : HasSum (fun p : divisorZeroIndex₀ g univ =>
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - (rho p).im) ^ 2))
      (logDeriv paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := by
    simpa [rho] using paperZetaCompletion_zeroKernel_hasSum_local grh t
  exact logDeriv_difference_le_seven_of_kernel rho hRho hExpansion t hLeft hRight hKernel

end PaperAZetaFoundation

namespace PaperAZetaFoundation

theorem norm_riemannZeta_logDeriv_quarter_le_five_U_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (t : ℝ) :
    ‖logDeriv riemannZeta ((1 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      5 * (10 + Real.log (4 + |t|)) := by
  let sLeft : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  let sRight : ℂ := (2 : ℂ) + (t : ℂ) * I
  let R : ℂ → ℂ := fun s => 1 / s + 1 / (s - 1)
  have hLeftRe : 0 < sLeft.re := by norm_num [sLeft]
  have hRightRe : 0 < sRight.re := by norm_num [sRight]
  have hLeftOne : sLeft ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num [sLeft] at this
  have hRightOne : sRight ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num [sRight] at this
  have hZetaLeft : riemannZeta sLeft ≠ 0 := by
    intro h
    have hZero := (paperZetaCompletion_zero_iff hLeftRe (by norm_num [sLeft])).mpr h
    have hRe := paperZetaCompletion_zero_re_eq_half_local grh hZero
    norm_num [sLeft] at hRe
  have hZetaRight : riemannZeta sRight ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by norm_num [sRight])
  have hLeftExpansion := paperZetaCompletion_logDeriv_eq hLeftRe hLeftOne hZetaLeft
  have hRightExpansion := paperZetaCompletion_logDeriv_eq hRightRe hRightOne hZetaRight
  have hCancel : logDeriv riemannZeta sLeft =
      (logDeriv paperZetaCompletion sLeft - logDeriv paperZetaCompletion sRight) +
        logDeriv riemannZeta sRight +
          (digamma (sRight / 2) - digamma (sLeft / 2)) / 2 + (R sRight - R sLeft) := by
    rw [hLeftExpansion, hRightExpansion]
    dsimp [R]
    ring
  have hCompletionDiff :
      ‖logDeriv paperZetaCompletion sLeft - logDeriv paperZetaCompletion sRight‖ ≤
        7 * (paperUq 1 t / 2) :=
    (paperZetaCompletion_logDeriv_difference_le_seven_local grh t).trans
      (mul_le_mul_of_nonneg_left (paperZetaCompletion_logDeriv_re_le_half_U t) (by norm_num))
  have hEuler : ‖logDeriv riemannZeta sRight‖ ≤ 2 :=
    norm_riemannZeta_logDeriv_le_two (by norm_num [sRight])
  have hPsi : ‖(digamma (sRight / 2) - digamma (sLeft / 2)) / 2‖ ≤ 4 := by
    have hz : 1 / 8 ≤ (sLeft / 2).re := by norm_num [sLeft]
    have h := PaperADigammaBound.norm_digamma_add_seven_eighths_sub_le hz
    have hArg : sLeft / 2 + (7 / 8 : ℂ) = sRight / 2 := by dsimp [sLeft, sRight]; ring
    rw [hArg] at h
    have hRe : (sLeft / 2).re = 1 / 8 := by norm_num [sLeft]
    rw [hRe] at h
    norm_num at h
    rw [norm_div]
    norm_num
    linarith
  have hInvL0 : ‖1 / sLeft‖ ≤ 4 := by
    have h := norm_reciprocal_le_of_abs_re (z := sLeft) (r := 1 / 4)
      (by norm_num) (by norm_num [sLeft])
    norm_num at h ⊢
    exact h
  have hInvL1 : ‖1 / (sLeft - 1)‖ ≤ 4 / 3 := by
    have h := norm_reciprocal_le_of_abs_re (z := sLeft - 1) (r := 3 / 4)
      (by norm_num) (by norm_num [sLeft])
    norm_num at h ⊢
    exact h
  have hInvR0 : ‖1 / sRight‖ ≤ 1 / 2 :=
    norm_reciprocal_le_of_abs_re (by norm_num) (by norm_num [sRight])
  have hInvR1 : ‖1 / (sRight - 1)‖ ≤ 1 := by
    have h := norm_reciprocal_le_of_abs_re (z := sRight - 1) (r := 1)
      (by norm_num) (by norm_num [sRight])
    simpa using h
  have hRational : ‖R sRight - R sLeft‖ ≤ 7 := by
    calc
      _ ≤ ‖R sRight‖ + ‖R sLeft‖ := norm_sub_le _ _
      _ ≤ (‖1 / sRight‖ + ‖1 / (sRight - 1)‖) +
          (‖1 / sLeft‖ + ‖1 / (sLeft - 1)‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ 7 := by linarith
  change ‖logDeriv riemannZeta sLeft‖ ≤ _
  rw [hCancel]
  calc
    _ ≤ ((‖logDeriv paperZetaCompletion sLeft - logDeriv paperZetaCompletion sRight‖ +
        ‖logDeriv riemannZeta sRight‖) +
        ‖(digamma (sRight / 2) - digamma (sLeft / 2)) / 2‖) + ‖R sRight - R sLeft‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ ((7 * (paperUq 1 t / 2) + 2) + 4) + 7 :=
      add_le_add (add_le_add (add_le_add hCompletionDiff hEuler) hPsi) hRational
    _ ≤ 5 * (10 + Real.log (4 + |t|)) := by
      have hU := paperUq_ge_ten 1 t
      simp only [paperUq, Nat.cast_one, one_mul] at hU ⊢
      linarith

end PaperAZetaFoundation

namespace PaperAZetaFoundation

theorem paperZetaZeroWindow_finset_card_le_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (t : ℝ)
    (s : Finset PaperZetaZeroIndex) (hs : ∀ p ∈ s, p ∈ paperZetaZeroWindow t) :
    (s.card : ℝ) ≤ (13 / 12 : ℝ) * paperUq 1 t := by
  have hLower : (s.card : ℝ) * (6 / 13 : ℝ) ≤
      (logDeriv paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := by
    calc
      _ = ∑ p ∈ s, (6 / 13 : ℝ) := by simp
      _ ≤ ∑ p ∈ s, (3 / 2 : ℝ) /
          ((3 / 2 : ℝ) ^ 2 + (t - (divisorZeroIndex₀_val p).im) ^ 2) :=
        Finset.sum_le_sum (fun p hp => zeroKernel_lower_of_abs_le_one (hs p hp))
      _ ≤ _ := sum_le_hasSum s (fun p _ => by positivity)
        (paperZetaCompletion_zeroKernel_hasSum_local grh t)
  have hUpper := paperZetaCompletion_logDeriv_re_le_half_U t
  nlinarith

end PaperAZetaFoundation

namespace PaperAZetaFoundation

theorem paperZetaZeroWindow_finite_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (t : ℝ) :
    (paperZetaZeroWindow t).Finite := by
  have hKernel := (paperZetaCompletion_zeroKernel_hasSum_local grh t).summable
  have hWindow := hKernel.subtype (paperZetaZeroWindow t)
  have hConstant : Summable (fun _ : paperZetaZeroWindow t => (6 / 13 : ℝ)) :=
    hWindow.of_nonneg_of_le (fun _ => by norm_num)
      (fun p => zeroKernel_lower_of_abs_le_one p.2)
  let : Finite (paperZetaZeroWindow t) :=
    Finite.of_summable_const (by norm_num : (0 : ℝ) < 6 / 13) hConstant
  exact Set.toFinite _

end PaperAZetaFoundation

namespace PaperAZetaFoundation

theorem paperZetaZeroWindow_ncard_le_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (t : ℝ) :
    ((paperZetaZeroWindow t).ncard : ℝ) ≤ (13 / 12 : ℝ) * paperUq 1 t := by
  have hFinite := paperZetaZeroWindow_finite_local grh t
  rw [Set.ncard_eq_toFinset_card _ hFinite]
  exact paperZetaZeroWindow_finset_card_le_local grh t hFinite.toFinset
    (fun p hp => hFinite.mem_toFinset.mp hp)

end PaperAZetaFoundation

namespace PaperAZetaFoundation

theorem paperZetaZeroSampling_le_local (grh : (GoldbachAudit.PaperA.ModulusGRH 1))
    {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hWeighted : Integrable (fun t => paperUq 1 t * (‖F t‖ + ‖deriv F t‖))) :
    Summable (fun p : PaperZetaZeroIndex => ‖F (divisorZeroIndex₀_val p).im‖) ∧
      (∑' p : PaperZetaZeroIndex, ‖F (divisorZeroIndex₀_val p).im‖) ≤
      (13 / 24 : ℝ) * ∫ t : ℝ, paperUq 1 t * (‖F t‖ + ‖deriv F t‖) := by
  have h := PaperAFTCSampling.sampled_norm_sum_le_of_overlap
    (fun p : PaperZetaZeroIndex => (divisorZeroIndex₀_val p).im)
    (fun t => (13 / 12 : ℝ) * paperUq 1 t) hF
    (fun t s hs => paperZetaZeroWindow_finset_card_le_local grh t s hs)
    (by simpa only [mul_assoc] using hWeighted.const_mul (13 / 12 : ℝ))
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp only [mul_assoc, integral_const_mul]
  ring

end PaperAZetaFoundation

namespace GoldbachAudit.PaperA

theorem exists_zeta_separated_height_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (a : ℝ) :
    ∃ t ∈ Ioo a (a + 1), ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
      1 / delta ≤ 5 * (PaperADirichletFoundation.paperUq 1 a +
        PaperADirichletFoundation.paperUq 1 (a + 1)) ∧
      ∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |t - (Complex.Hadamard.divisorZeroIndex₀_val p).im| := by
  classical
  let sA := (PaperAZetaFoundation.paperZetaZeroWindow_finite_local grh a).toFinset
  let sB := (PaperAZetaFoundation.paperZetaZeroWindow_finite_local grh (a + 1)).toFinset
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
    apply PaperAZetaFoundation.paperZetaZeroWindow_finset_card_le_local grh a
    intro p hp
    exact (PaperAZetaFoundation.paperZetaZeroWindow_finite_local grh a).mem_toFinset.mp hp
  have hB : (sB.card : ℝ) ≤ (13 / 12 : ℝ) * PaperADirichletFoundation.paperUq 1 (a + 1) := by
    apply PaperAZetaFoundation.paperZetaZeroWindow_finset_card_le_local grh (a + 1)
    intro p hp
    exact (PaperAZetaFoundation.paperZetaZeroWindow_finite_local grh (a + 1)).mem_toFinset.mp hp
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
          ((PaperAZetaFoundation.paperZetaZeroWindow_finite_local grh a).mem_toFinset.mpr h)
      have hNotB : ¬ |(a + 1) - gamma p| ≤ 1 := by
        intro h
        apply hp
        exact Finset.mem_union_right sA
          ((PaperAZetaFoundation.paperZetaZeroWindow_finite_local grh (a + 1)).mem_toFinset.mpr h)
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

namespace GoldbachAudit.PaperA

theorem exists_symmetric_zeta_separated_height_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) (a : ℝ) :
    ∃ t ∈ Ioo a (a + 1), ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
      1 / delta ≤ 16 * PaperADirichletFoundation.paperUq 1 t ∧
      (∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |t - (divisorZeroIndex₀_val p).im|) ∧
      (∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |-t - (divisorZeroIndex₀_val p).im|) := by
  obtain ⟨t, ht, delta, hDelta, hOne, hReciprocal, hSeparated⟩ := exists_zeta_separated_height_local grh a
  refine ⟨t, ht, delta, hDelta, hOne, ?_, hSeparated, zeta_height_separated_neg hSeparated⟩
  obtain ⟨hA, hB⟩ := nearby_unit_interval_Uq_bounds ht
  linarith [PaperADirichletFoundation.paperUq_ge_ten 1 t]

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

theorem paperZetaCompletion_horizontal_difference_le_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1))
    {sigma t delta : ℝ} (hLo : 1 / 4 ≤ sigma) (hHi : sigma ≤ 2)
    (hDelta : 0 < delta) (hDeltaOne : delta ≤ 1)
    (hSeparated : ∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
      delta ≤ |t - (divisorZeroIndex₀_val p).im|) :
    ‖logDeriv PaperAZetaFoundation.paperZetaCompletion ((sigma : ℂ) + (t : ℂ) * I) -
      logDeriv PaperAZetaFoundation.paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)‖ ≤
        2 * PaperADirichletFoundation.paperUq 1 t / delta := by
  let rho : PaperAZetaFoundation.PaperZetaZeroIndex → ℂ :=
    fun p => divisorZeroIndex₀_val p + 2
  have hRho (p) : (rho p).re = 1 / 2 :=
    PaperAZetaFoundation.paperZetaCompletion_zero_re_eq_half_local grh
      (PaperAZetaFoundation.paperZetaCompletion_index_eq_zero p)
  obtain ⟨B, hB⟩ := PaperAZetaFoundation.paperZetaCompletion_hasSum_logDeriv
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, PaperAZetaFoundation.paperZetaCompletion z ≠ 0 →
      HasSum (fun p => 1 / (z - rho p) + 1 / (rho p - 2))
        (logDeriv PaperAZetaFoundation.paperZetaCompletion z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, add_sub_cancel_right] using hB z hz
  have hKernel : HasSum (fun p => (3 / 2 : ℝ) /
      ((3 / 2 : ℝ) ^ 2 + (t - (rho p).im) ^ 2))
      (logDeriv PaperAZetaFoundation.paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := by
    simpa [rho] using PaperAZetaFoundation.paperZetaCompletion_zeroKernel_hasSum_local grh t
  have h := logDeriv_strip_difference_le_kernel rho hRho hExpansion hLo hHi hDelta hDeltaOne t
    (by simpa [rho] using hSeparated)
    (paperZetaCompletion_ne_zero_of_height_separated hDelta hSeparated)
    (PaperAZetaFoundation.paperZetaCompletion_ne_zero_of_one_le_re (by norm_num)) hKernel
  calc
    _ ≤ (4 / delta) *
        (logDeriv PaperAZetaFoundation.paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := h
    _ ≤ (4 / delta) * (PaperADirichletFoundation.paperUq 1 t / 2) :=
      mul_le_mul_of_nonneg_left (PaperAZetaFoundation.paperZetaCompletion_logDeriv_re_le_half_U t)
        (by positivity)
    _ = _ := by ring

end GoldbachAudit.PaperA

namespace GoldbachAudit.PaperA

theorem exists_horizontal_zeta_logDeriv_bound_local
    (grh : (GoldbachAudit.PaperA.ModulusGRH 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ sigma t delta : ℝ,
      1 / 4 ≤ sigma → sigma ≤ 2 → 1 ≤ |t| → 0 < delta → delta ≤ 1 →
      (∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |t - (divisorZeroIndex₀_val p).im|) →
      ‖logDeriv riemannZeta ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        2 * PaperADirichletFoundation.paperUq 1 t / delta +
          C * Real.log (|t| + 2) + 6 := by
  obtain ⟨C, hC, hPsi⟩ := Complex.exists_norm_digamma_le_log
    (a := (1 / 8 : ℝ)) (b := (1 : ℝ)) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro sigma t delta hLo hHi hT hDelta hDeltaOne hSeparated
  let s : ℂ := (sigma : ℂ) + (t : ℂ) * I
  let s0 : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hsRe : 0 < s.re := by dsimp [s]; norm_num; linarith
  have hs1 : s ≠ 1 := by
    intro h
    have hIm := congrArg Complex.im h
    norm_num [s] at hIm
    rw [hIm, abs_zero] at hT
    norm_num at hT
  have hs01 : s0 ≠ 1 := by intro h; have hRe := congrArg Complex.re h; norm_num [s0] at hRe
  have hPhi : PaperAZetaFoundation.paperZetaCompletion s ≠ 0 :=
    paperZetaCompletion_ne_zero_of_height_separated hDelta hSeparated
  have hZeta : riemannZeta s ≠ 0 := by
    by_cases hOne : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re hOne
    · intro hZero
      exact hPhi ((PaperAZetaFoundation.paperZetaCompletion_zero_iff hsRe (lt_of_not_ge hOne)).2 hZero)
  have hZeta0 : riemannZeta s0 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by dsimp [s0]; norm_num)
  have hLeft := PaperAZetaFoundation.paperZetaCompletion_logDeriv_eq hsRe hs1 hZeta
  have hRight := PaperAZetaFoundation.paperZetaCompletion_logDeriv_eq
    (s := s0) (by dsimp [s0]; norm_num) hs01 hZeta0
  have hCancel : logDeriv riemannZeta s =
      (logDeriv PaperAZetaFoundation.paperZetaCompletion s -
        logDeriv PaperAZetaFoundation.paperZetaCompletion s0) +
      logDeriv riemannZeta s0 + (digamma (s0 / 2) - digamma (s / 2)) / 2 +
        (1 / s0 + 1 / (s0 - 1) - 1 / s - 1 / (s - 1)) := by
    rw [hLeft, hRight]
    ring
  have hDifference := paperZetaCompletion_horizontal_difference_le_local grh hLo hHi hDelta hDeltaOne hSeparated
  have hEuler : ‖logDeriv riemannZeta s0‖ ≤ 2 :=
    PaperAZetaFoundation.norm_riemannZeta_logDeriv_le_two (by dsimp [s0]; norm_num)
  have hPsiBound {w : ℂ} (hReLo : 1 / 4 ≤ w.re) (hReHi : w.re ≤ 2) (hIm : w.im = t) :
      ‖digamma (w / 2)‖ ≤ C * Real.log (|t| + 2) := by
    have hReal : (w / 2).re = w.re / 2 := by simp
    have hImag : (w / 2).im = w.im / 2 := by simp
    have h := hPsi (w / 2) (by rw [hReal]; linarith) (by rw [hReal]; linarith)
    calc
      _ ≤ C * Real.log (|(w / 2).im| + 2) := h
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.log_le_log (by positivity)
        rw [hImag, hIm, abs_div]
        norm_num
  have hPsiS : ‖digamma (s / 2)‖ ≤ C * Real.log (|t| + 2) :=
    hPsiBound (by dsimp [s]; simpa using hLo) (by dsimp [s]; simpa using hHi) (by simp [s])
  have hPsiS0 : ‖digamma (s0 / 2)‖ ≤ C * Real.log (|t| + 2) :=
    hPsiBound (by dsimp [s0]; norm_num) (by dsimp [s0]; norm_num) (by simp [s0])
  have hPsiDiff : ‖(digamma (s0 / 2) - digamma (s / 2)) / 2‖ ≤ C * Real.log (|t| + 2) := by
    rw [norm_div]
    norm_num
    have h := norm_sub_le (digamma (s0 / 2)) (digamma (s / 2))
    linarith
  have hRat : ‖1 / s0 + 1 / (s0 - 1) - 1 / s - 1 / (s - 1)‖ ≤ 4 := by
    have h1 := norm_reciprocal_le_one_of_abs_im (z := s0) (by simpa [s0] using hT)
    have h2 := norm_reciprocal_le_one_of_abs_im (z := s0 - 1) (by simpa [s0] using hT)
    have h3 := norm_reciprocal_le_one_of_abs_im (z := s) (by simpa [s] using hT)
    have h4 := norm_reciprocal_le_one_of_abs_im (z := s - 1) (by simpa [s] using hT)
    calc
      _ ≤ (‖1 / s0‖ + ‖1 / (s0 - 1)‖) + ‖1 / s‖ + ‖1 / (s - 1)‖ :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ 4 := by linarith
  change ‖logDeriv riemannZeta s‖ ≤ _
  rw [hCancel]
  calc
    _ ≤ (‖logDeriv PaperAZetaFoundation.paperZetaCompletion s -
        logDeriv PaperAZetaFoundation.paperZetaCompletion s0‖ + ‖logDeriv riemannZeta s0‖) +
        ‖(digamma (s0 / 2) - digamma (s / 2)) / 2‖ +
          ‖1 / s0 + 1 / (s0 - 1) - 1 / s - 1 / (s - 1)‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by dsimp [s, s0] at *; linarith

end GoldbachAudit.PaperA
