import PaperASquaredContour

/-!
The finite contour sums use each distinct zero with its analytic order.
This module identifies those sums with the actual centered divisor index,
then proves absolute summability and exhaustion by increasing heights.
-/

noncomputable section

set_option autoImplicit false

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition

namespace GoldbachAudit.PaperA

def zetaHeightIndexFinset (grh : PrimitiveDirichletGRH) (T : ℝ) : Finset PaperZetaZeroIndex :=
  (boundedZetaZeroIndices_finite grh T).toFinset

theorem shiftedCompletion_order_at (rho : ℂ) :
    analyticOrderNatAt (fun w : ℂ => paperZetaCompletion (w + 2)) (rho - 2) =
      analyticOrderNatAt paperZetaCompletion rho := by
  let shift : ℂ → ℂ := fun w => w + 2
  have hAnalytic : AnalyticAt ℂ shift (rho - 2) := by fun_prop
  have hDeriv : deriv shift (rho - 2) ≠ 0 := by simp [shift]
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := paperZetaCompletion)
    (g := shift) (z₀ := rho - 2) hAnalytic hDeriv
  simpa [analyticOrderNatAt, shift, Function.comp_def] using congrArg ENat.toNat h

theorem zetaHeightFiber_eq_full_fiber (grh : PrimitiveDirichletGRH) (T : ℝ) {rho : ℂ}
    (hRho : rho ∈ zetaHeightPoints grh T) :
    (zetaHeightIndexFinset grh T).filter (fun p => zetaZeroPoint p = rho) =
      divisorZeroIndex₀_fiberFinset (fun w : ℂ => paperZetaCompletion (w + 2)) (rho - 2) := by
  classical
  ext p
  constructor
  · intro hp
    have hpEq := (Finset.mem_filter.mp hp).2
    apply (mem_divisorZeroIndex₀_fiberFinset _ _ p).mpr
    dsimp [zetaZeroPoint] at hpEq
    linear_combination hpEq
  · intro hp
    have hpVal := (mem_divisorZeroIndex₀_fiberFinset _ _ p).mp hp
    have hpEq : zetaZeroPoint p = rho := by dsimp [zetaZeroPoint]; rw [hpVal]; ring
    apply Finset.mem_filter.mpr
    refine ⟨?_, hpEq⟩
    apply (boundedZetaZeroIndices_finite grh T).mem_toFinset.mpr
    change |(zetaZeroPoint p).im| < T
    rw [hpEq]
    exact ((mem_zetaHeightPoints grh T rho).mp hRho).2

theorem zetaHeightFiber_card (grh : PrimitiveDirichletGRH) (T : ℝ) {rho : ℂ}
    (hRho : rho ∈ zetaHeightPoints grh T) :
    ((zetaHeightIndexFinset grh T).filter (fun p => zetaZeroPoint p = rho)).card =
      analyticOrderNatAt paperZetaCompletion rho := by
  have hZero := ((mem_zetaHeightPoints grh T rho).mp hRho).1
  have hShiftNe : rho - 2 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith [(paperZetaCompletion_zero_in_strip hZero).2]
  have hg : Differentiable ℂ (fun w : ℂ => paperZetaCompletion (w + 2)) :=
    paperZetaCompletion_differentiable.comp (by fun_prop)
  rw [zetaHeightFiber_eq_full_fiber grh T hRho,
    divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hg hShiftNe,
    shiftedCompletion_order_at]

/-- Counting multiplicity by analytic order agrees exactly with the genuine divisor-zero index. -/
theorem zetaHeightMultiplicitySum_eq_indexSum (grh : PrimitiveDirichletGRH) (T : ℝ) (H : ℂ → ℂ) :
    (∑ rho ∈ zetaHeightPoints grh T, (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho) =
      ∑ p ∈ zetaHeightIndexFinset grh T, H (zetaZeroPoint p) := by
  classical
  have hMap : ∀ p ∈ zetaHeightIndexFinset grh T, zetaZeroPoint p ∈ zetaHeightPoints grh T := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hFiber := Finset.sum_fiberwise_of_maps_to' hMap H
  calc
    _ = ∑ rho ∈ zetaHeightPoints grh T,
        ∑ p ∈ (zetaHeightIndexFinset grh T).filter (fun p => zetaZeroPoint p = rho), H rho := by
      apply Finset.sum_congr rfl
      intro rho hp
      rw [Finset.sum_const, nsmul_eq_mul, zetaHeightFiber_card grh T hp]
    _ = _ := hFiber

theorem norm_scaledSquaredMellin_at_zero {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) (p : PaperZetaZeroIndex) :
    ‖scaledSquaredMellin X (zetaZeroPoint p)‖ =
      Real.sqrt X * ‖paperSquaredMellin (zetaZeroPoint p)‖ := by
  have hRe := paperZetaCompletion_zero_re_eq_half grh (paperZetaCompletion_index_eq_zero p)
  rw [scaledSquaredMellin, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
    show (zetaZeroPoint p).re = 1 / 2 from hRe, ← Real.sqrt_eq_rpow]

theorem scaledSquaredMellin_zero_norm_summable {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) :
    Summable (fun p : PaperZetaZeroIndex => ‖scaledSquaredMellin X (zetaZeroPoint p)‖) := by
  have hF := (paperSquaredMellin_zetaZero_norm_summable_and_le grh).1
  have h := hF.mul_left (Real.sqrt X)
  exact h.congr (fun p => (norm_scaledSquaredMellin_at_zero hX grh p).symm)

theorem scaledSquaredMellin_zero_summable {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) :
    Summable (fun p : PaperZetaZeroIndex => scaledSquaredMellin X (zetaZeroPoint p)) :=
  summable_norm_iff.mp (scaledSquaredMellin_zero_norm_summable hX grh)

/-- The actual scaled zero sum costs at most `240 sqrt X`. -/
theorem norm_scaledSquaredMellin_zero_tsum_le {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) :
    ‖∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p)‖ ≤ 240 * Real.sqrt X := by
  calc
    _ ≤ ∑' p : PaperZetaZeroIndex, ‖scaledSquaredMellin X (zetaZeroPoint p)‖ :=
      norm_tsum_le_tsum_norm (scaledSquaredMellin_zero_norm_summable hX grh)
    _ = Real.sqrt X * ∑' p : PaperZetaZeroIndex, ‖paperSquaredMellin (zetaZeroPoint p)‖ := by
      simp_rw [norm_scaledSquaredMellin_at_zero hX grh]
      exact tsum_mul_left
    _ ≤ Real.sqrt X * 240 := mul_le_mul_of_nonneg_left
      (paperSquaredMellin_zetaZero_norm_summable_and_le grh).2 (Real.sqrt_nonneg _)
    _ = 240 * Real.sqrt X := by ring

theorem zetaHeightIndexFinset_tendsto_atTop (grh : PrimitiveDirichletGRH)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => zetaHeightIndexFinset grh (T n)) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  induction s using Finset.cons_induction with
  | empty => exact Filter.Eventually.of_forall (fun _ => Finset.empty_subset _)
  | cons p s hp ih =>
    filter_upwards [ih, hT.eventually (eventually_gt_atTop |(zetaZeroPoint p).im|)] with n hn hpHeight
    intro q hq
    rcases Finset.mem_cons.mp hq with hq | hq
    · subst q
      exact (boundedZetaZeroIndices_finite grh (T n)).mem_toFinset.mpr hpHeight
    · exact hn hq

/-- Height exhaustion converges to the actual multiplicity-indexed absolutely convergent sum. -/
theorem zetaHeightMultiplicitySum_tendsto {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => ∑ rho ∈ zetaHeightPoints grh (T n),
      (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho)
      atTop (𝓝 (∑' p : PaperZetaZeroIndex, scaledSquaredMellin X (zetaZeroPoint p))) := by
  have h := (scaledSquaredMellin_zero_summable hX grh).hasSum.comp
    (zetaHeightIndexFinset_tendsto_atTop grh hT)
  have hEq : (fun n => ∑ rho ∈ zetaHeightPoints grh (T n),
      (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho) =
      (fun n => ∑ p ∈ zetaHeightIndexFinset grh (T n), scaledSquaredMellin X (zetaZeroPoint p)) := by
    funext n
    exact zetaHeightMultiplicitySum_eq_indexSum grh (T n) (scaledSquaredMellin X)
  rw [hEq]
  exact h

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.shiftedCompletion_order_at
#print axioms GoldbachAudit.PaperA.shiftedCompletion_order_at
#check GoldbachAudit.PaperA.zetaHeightFiber_eq_full_fiber
#print axioms GoldbachAudit.PaperA.zetaHeightFiber_eq_full_fiber
#check GoldbachAudit.PaperA.zetaHeightFiber_card
#print axioms GoldbachAudit.PaperA.zetaHeightFiber_card
#check GoldbachAudit.PaperA.zetaHeightMultiplicitySum_eq_indexSum
#print axioms GoldbachAudit.PaperA.zetaHeightMultiplicitySum_eq_indexSum
#check GoldbachAudit.PaperA.norm_scaledSquaredMellin_at_zero
#print axioms GoldbachAudit.PaperA.norm_scaledSquaredMellin_at_zero
#check GoldbachAudit.PaperA.scaledSquaredMellin_zero_norm_summable
#print axioms GoldbachAudit.PaperA.scaledSquaredMellin_zero_norm_summable
#check GoldbachAudit.PaperA.scaledSquaredMellin_zero_summable
#print axioms GoldbachAudit.PaperA.scaledSquaredMellin_zero_summable
#check GoldbachAudit.PaperA.norm_scaledSquaredMellin_zero_tsum_le
#print axioms GoldbachAudit.PaperA.norm_scaledSquaredMellin_zero_tsum_le
#check GoldbachAudit.PaperA.zetaHeightIndexFinset_tendsto_atTop
#print axioms GoldbachAudit.PaperA.zetaHeightIndexFinset_tendsto_atTop
#check GoldbachAudit.PaperA.zetaHeightMultiplicitySum_tendsto
#print axioms GoldbachAudit.PaperA.zetaHeightMultiplicitySum_tendsto
