import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import PaperAZeroCounting

/-!
The fundamental-theorem-of-calculus point evaluation bound used in the
zero sampling argument. This is a theorem for a general C1 function;
its application to the paper's Mellin transform is a separate obligation.
-/

noncomputable section

open MeasureTheory Set

set_option autoImplicit false

namespace PaperAFTCSampling

theorem norm_endpoint_le_left_unit_integral {F : ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (c : ℝ) :
    ‖F c‖ ≤ ∫ u in (c - 1)..c, (‖F u‖ + ‖deriv F u‖) := by
  have hN : Continuous (fun u => ‖F u‖) := hF.continuous.norm
  have hD : Continuous (fun u => ‖deriv F u‖) := hF.continuous_deriv_one.norm
  let B : ℝ := ∫ u in (c - 1)..c, ‖deriv F u‖
  have hPoint : ∀ u ∈ Icc (c - 1) c, ‖F c‖ ≤ ‖F u‖ + B := by
    intro u hu
    have hFTC := intervalIntegral.integral_deriv_of_contDiffOn_Icc hF.contDiffOn hu.2
    have hDiff : ‖F c - F u‖ ≤ ∫ v in u..c, ‖deriv F v‖ := by
      rw [← hFTC]
      exact intervalIntegral.norm_integral_le_integral_norm hu.2
    have hDom : (∫ v in u..c, ‖deriv F v‖) ≤ B :=
      intervalIntegral.integral_mono_interval hu.1 hu.2 le_rfl
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hD.intervalIntegrable _ _)
    have hTriangle : ‖F c‖ ≤ ‖F u‖ + ‖F c - F u‖ := by
      have hEq : F u + (F c - F u) = F c := by abel
      simpa only [hEq] using norm_add_le (F u) (F c - F u)
    exact hTriangle.trans (add_le_add le_rfl (hDiff.trans hDom))
  have hAverage := intervalIntegral.integral_mono_on (by linarith : c - 1 ≤ c)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ‖F c‖) volume (c - 1) c)
    ((hN.add continuous_const).intervalIntegrable _ _) hPoint
  change (∫ u in (c - 1)..c, ‖F c‖) ≤
    ∫ u in (c - 1)..c, (‖F u‖ + B) at hAverage
  rw [intervalIntegral.integral_add (hN.intervalIntegrable _ _)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume (c - 1) c)] at hAverage
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hAverage
  rw [intervalIntegral.integral_add (hN.intervalIntegrable _ _) (hD.intervalIntegrable _ _)]
  dsimp [B] at hAverage
  nlinarith

theorem norm_endpoint_le_right_unit_integral {F : ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (c : ℝ) :
    ‖F c‖ ≤ ∫ u in c..(c + 1), (‖F u‖ + ‖deriv F u‖) := by
  have hN : Continuous (fun u => ‖F u‖) := hF.continuous.norm
  have hD : Continuous (fun u => ‖deriv F u‖) := hF.continuous_deriv_one.norm
  let B : ℝ := ∫ u in c..(c + 1), ‖deriv F u‖
  have hPoint : ∀ u ∈ Icc c (c + 1), ‖F c‖ ≤ ‖F u‖ + B := by
    intro u hu
    have hFTC := intervalIntegral.integral_deriv_of_contDiffOn_Icc hF.contDiffOn hu.1
    have hDiff : ‖F u - F c‖ ≤ ∫ v in c..u, ‖deriv F v‖ := by
      rw [← hFTC]
      exact intervalIntegral.norm_integral_le_integral_norm hu.1
    have hDom : (∫ v in c..u, ‖deriv F v‖) ≤ B :=
      intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hD.intervalIntegrable _ _)
    have hTriangle : ‖F c‖ ≤ ‖F u‖ + ‖F u - F c‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (F u) (F u - F c)
    exact hTriangle.trans (add_le_add le_rfl (hDiff.trans hDom))
  have hAverage := intervalIntegral.integral_mono_on (by linarith : c ≤ c + 1)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ‖F c‖) volume c (c + 1))
    ((hN.add continuous_const).intervalIntegrable _ _) hPoint
  change (∫ u in c..(c + 1), ‖F c‖) ≤
    ∫ u in c..(c + 1), (‖F u‖ + B) at hAverage
  rw [intervalIntegral.integral_add (hN.intervalIntegrable _ _)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume c (c + 1))] at hAverage
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hAverage
  rw [intervalIntegral.integral_add (hN.intervalIntegrable _ _) (hD.intervalIntegrable _ _)]
  dsimp [B] at hAverage
  nlinarith

/-- The exact one-half pointwise sampling constant from the paper. -/
theorem norm_apply_le_half_unit_integral {F : ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (c : ℝ) :
    ‖F c‖ ≤ (1 / 2 : ℝ) *
      ∫ u in (c - 1)..(c + 1), (‖F u‖ + ‖deriv F u‖) := by
  have hLeft := norm_endpoint_le_left_unit_integral hF c
  have hRight := norm_endpoint_le_right_unit_integral hF c
  have hIntegrand : Continuous (fun u => ‖F u‖ + ‖deriv F u‖) :=
    hF.continuous.norm.add hF.continuous_deriv_one.norm
  have hAdd := add_le_add hLeft hRight
  rw [intervalIntegral.integral_add_adjacent_intervals (hIntegrand.intervalIntegrable _ _)
    (hIntegrand.intervalIntegrable _ _)] at hAdd
  linarith

/-- Finite overlap controls every finite sample sum. Passing to the bounded
nonnegative finite sums also proves the full series summable, so no separate
summability assumption on the sampled values is needed. -/
theorem sampled_norm_sum_le_of_overlap {iota : Type*}
    (gamma : iota → ℝ) (M : ℝ → ℝ) {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hOverlap : ∀ (t : ℝ) (s : Finset iota),
      (∀ i ∈ s, |t - gamma i| ≤ 1) → (s.card : ℝ) ≤ M t)
    (hWeighted : Integrable (fun t => M t * (‖F t‖ + ‖deriv F t‖))) :
    Summable (fun i => ‖F (gamma i)‖) ∧
      (∑' i, ‖F (gamma i)‖) ≤
        (1 / 2 : ℝ) * ∫ t : ℝ, M t * (‖F t‖ + ‖deriv F t‖) := by
  classical
  let H : ℝ → ℝ := fun t => ‖F t‖ + ‖deriv F t‖
  have hH : Continuous H := hF.continuous.norm.add hF.continuous_deriv_one.norm
  have hHNonneg : ∀ t, 0 ≤ H t := fun t => add_nonneg (norm_nonneg _) (norm_nonneg _)
  let A : iota → ℝ → ℝ := fun i => (Ioc (gamma i - 1) (gamma i + 1)).indicator H
  have hA : ∀ i, Integrable (A i) := by
    intro i
    apply (integrable_indicator_iff measurableSet_Ioc).2
    exact (hH.intervalIntegrable _ _).1
  have hIntegralA : ∀ i,
      (∫ t : ℝ, A i t) = ∫ t in (gamma i - 1)..(gamma i + 1), H t := by
    intro i
    dsimp only [A]
    rw [integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (by linarith : gamma i - 1 ≤ gamma i + 1)]
  have hFiniteBound : ∀ s : Finset iota, ∑ i ∈ s, ‖F (gamma i)‖ ≤
      (1 / 2 : ℝ) * ∫ t : ℝ, M t * (‖F t‖ + ‖deriv F t‖) := by
    intro s
    have hPoint : ∀ t : ℝ, (∑ i ∈ s, A i t) ≤ M t * H t := by
      intro t
      let r : Finset iota := s.filter (fun i => t ∈ Ioc (gamma i - 1) (gamma i + 1))
      have hCount : (r.card : ℝ) ≤ M t := by
        apply hOverlap t r
        intro i hi
        have hu := (Finset.mem_filter.mp hi).2
        apply abs_le.mpr
        constructor <;> linarith [hu.1, hu.2]
      have hSum : (∑ i ∈ s, A i t) = (r.card : ℝ) * H t := by
        calc
          _ = ∑ i ∈ r, H t := by
            dsimp only [A, r]
            simp only [Finset.sum_filter, Set.indicator_apply]
          _ = _ := by simp
      rw [hSum]
      exact mul_le_mul_of_nonneg_right hCount (hHNonneg t)
    have hSumIntegrable : Integrable (fun t => ∑ i ∈ s, A i t) :=
      integrable_finsetSum s (fun i _ => hA i)
    have hIntegral := integral_mono hSumIntegrable hWeighted hPoint
    calc
      _ ≤ ∑ i ∈ s, (1 / 2 : ℝ) * (∫ t : ℝ, A i t) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hIntegralA i]
        exact norm_apply_le_half_unit_integral hF (gamma i)
      _ = (1 / 2 : ℝ) * ∫ t : ℝ, ∑ i ∈ s, A i t := by
        rw [integral_finsetSum s (fun i _ => hA i), Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hIntegral (by norm_num)
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hFiniteBound,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hFiniteBound⟩

/-- The general sampling bridge applied to the actual nonprincipal primitive
zero family. The remaining transform-specific hypothesis is displayed as
weighted integrability; the Mellin/Fourier construction must supply it. -/
theorem paperZeroSampling_le {q : ℕ} [NeZero q]
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH)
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
    (fun t s hs => PaperADirichletFoundation.paperZeroWindow_finset_card_le
      grh hχ hPrimitive t s hs)
    (by simpa only [mul_assoc] using hWeighted.const_mul (13 / 12 : ℝ))
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp only [mul_assoc, integral_const_mul]
  ring

end PaperAFTCSampling

#check PaperAFTCSampling.norm_apply_le_half_unit_integral
#print axioms PaperAFTCSampling.norm_apply_le_half_unit_integral
#check PaperAFTCSampling.sampled_norm_sum_le_of_overlap
#print axioms PaperAFTCSampling.sampled_norm_sum_le_of_overlap
#check PaperAFTCSampling.paperZeroSampling_le
#print axioms PaperAFTCSampling.paperZeroSampling_le
