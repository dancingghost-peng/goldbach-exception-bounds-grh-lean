import PaperADirichletFiniteContour

/-! Actual Dirichlet zero multiplicities and exhaustion of their centered divisor index. -/

noncomputable section

set_option autoImplicit false

open Complex Complex.Hadamard Set Filter
open scoped Topology
open PaperADirichletFoundation

namespace GoldbachAudit.PaperA

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def dirichletHeightIndexFinset (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (T : ℝ) :
    Finset (PaperZeroIndex χ) := (boundedDirichletZeroIndices_finite hχ hPrimitive T).toFinset

theorem shiftedDirichletCompletion_order_at (χ : DirichletCharacter ℂ q) (rho : ℂ) :
    analyticOrderNatAt (fun w : ℂ => paperCompletedL χ (w + 2)) (rho - 2) =
      analyticOrderNatAt (paperCompletedL χ) rho := by
  let shift : ℂ → ℂ := fun w => w + 2
  have hAnalytic : AnalyticAt ℂ shift (rho - 2) := by fun_prop
  have hDeriv : deriv shift (rho - 2) ≠ 0 := by simp [shift]
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := paperCompletedL χ)
    (g := shift) (z₀ := rho - 2) hAnalytic hDeriv
  simpa [analyticOrderNatAt, shift, Function.comp_def] using congrArg ENat.toNat h

theorem dirichletHeightFiber_eq_full_fiber (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive)
    (T : ℝ) {rho : ℂ} (hRho : rho ∈ dirichletHeightPoints hχ hPrimitive T) :
    (dirichletHeightIndexFinset hχ hPrimitive T).filter (fun p => dirichletZeroPoint χ p = rho) =
      divisorZeroIndex₀_fiberFinset (fun w : ℂ => paperCompletedL χ (w + 2)) (rho - 2) := by
  classical
  ext p
  constructor
  · intro hp
    have hpEq := (Finset.mem_filter.mp hp).2
    apply (mem_divisorZeroIndex₀_fiberFinset _ _ p).mpr
    dsimp [dirichletZeroPoint] at hpEq
    linear_combination hpEq
  · intro hp
    have hpVal := (mem_divisorZeroIndex₀_fiberFinset _ _ p).mp hp
    have hpEq : dirichletZeroPoint χ p = rho := by dsimp [dirichletZeroPoint]; rw [hpVal]; ring
    apply Finset.mem_filter.mpr
    refine ⟨?_, hpEq⟩
    apply (boundedDirichletZeroIndices_finite hχ hPrimitive T).mem_toFinset.mpr
    change |(dirichletZeroPoint χ p).im| < T
    rw [hpEq]
    exact ((mem_dirichletHeightPoints hχ hPrimitive T rho).mp hRho).2

theorem dirichletHeightFiber_card (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (T : ℝ) {rho : ℂ}
    (hRho : rho ∈ dirichletHeightPoints hχ hPrimitive T) :
    ((dirichletHeightIndexFinset hχ hPrimitive T).filter (fun p => dirichletZeroPoint χ p = rho)).card =
      analyticOrderNatAt (paperCompletedL χ) rho := by
  have hZero := ((mem_dirichletHeightPoints hχ hPrimitive T rho).mp hRho).1
  have hShiftNe : rho - 2 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith [(paperCompletedL_zero_in_strip hχ hPrimitive hZero).2]
  have hg : Differentiable ℂ (fun w : ℂ => paperCompletedL χ (w + 2)) :=
    (paperCompletedL_differentiable hχ).comp (by fun_prop)
  rw [dirichletHeightFiber_eq_full_fiber hχ hPrimitive T hRho,
    divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hg hShiftNe,
    shiftedDirichletCompletion_order_at]

theorem dirichletHeightMultiplicitySum_eq_indexSum (hχ : χ ≠ 1)
    (hPrimitive : χ.IsPrimitive) (T : ℝ) (H : ℂ → ℂ) :
    (∑ rho ∈ dirichletHeightPoints hχ hPrimitive T,
      (analyticOrderNatAt (paperCompletedL χ) rho : ℂ) * H rho) =
      ∑ p ∈ dirichletHeightIndexFinset hχ hPrimitive T, H (dirichletZeroPoint χ p) := by
  classical
  have hMap : ∀ p ∈ dirichletHeightIndexFinset hχ hPrimitive T,
      dirichletZeroPoint χ p ∈ dirichletHeightPoints hχ hPrimitive T := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hFiber := Finset.sum_fiberwise_of_maps_to' hMap H
  calc
    _ = ∑ rho ∈ dirichletHeightPoints hχ hPrimitive T,
        ∑ p ∈ (dirichletHeightIndexFinset hχ hPrimitive T).filter
          (fun p => dirichletZeroPoint χ p = rho), H rho := by
      apply Finset.sum_congr rfl
      intro rho hp
      rw [Finset.sum_const, nsmul_eq_mul, dirichletHeightFiber_card hχ hPrimitive T hp]
    _ = _ := hFiber

theorem dirichletHeightIndexFinset_tendsto_atTop (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => dirichletHeightIndexFinset hχ hPrimitive (T n)) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  induction s using Finset.cons_induction with
  | empty => exact Filter.Eventually.of_forall (fun _ => Finset.empty_subset _)
  | cons p s hp ih =>
    filter_upwards [ih, hT.eventually (eventually_gt_atTop |(dirichletZeroPoint χ p).im|)] with n hn hpHeight
    intro r hr
    rcases Finset.mem_cons.mp hr with hr | hr
    · subst r
      exact (boundedDirichletZeroIndices_finite hχ hPrimitive (T n)).mem_toFinset.mpr hpHeight
    · exact hn hr

theorem dirichletHeightMultiplicitySum_tendsto (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive)
    {H : ℂ → ℂ} (hSum : Summable (fun p : PaperZeroIndex χ => H (dirichletZeroPoint χ p)))
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => ∑ rho ∈ dirichletHeightPoints hχ hPrimitive (T n),
      (analyticOrderNatAt (paperCompletedL χ) rho : ℂ) * H rho) atTop
      (𝓝 (∑' p : PaperZeroIndex χ, H (dirichletZeroPoint χ p))) := by
  have h := hSum.hasSum.comp (dirichletHeightIndexFinset_tendsto_atTop hχ hPrimitive hT)
  have hEq : (fun n => ∑ rho ∈ dirichletHeightPoints hχ hPrimitive (T n),
      (analyticOrderNatAt (paperCompletedL χ) rho : ℂ) * H rho) =
      (fun n => ∑ p ∈ dirichletHeightIndexFinset hχ hPrimitive (T n), H (dirichletZeroPoint χ p)) := by
    funext n
    exact dirichletHeightMultiplicitySum_eq_indexSum hχ hPrimitive (T n) H
  rw [hEq]
  exact h

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.dirichletHeightMultiplicitySum_eq_indexSum
#print axioms GoldbachAudit.PaperA.dirichletHeightMultiplicitySum_eq_indexSum
#check GoldbachAudit.PaperA.dirichletHeightMultiplicitySum_tendsto
#print axioms GoldbachAudit.PaperA.dirichletHeightMultiplicitySum_tendsto
