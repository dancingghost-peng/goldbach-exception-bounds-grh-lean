import PaperARectangleResidues
import PaperASquaredExplicitFormula
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.LinearCombination

/-!
Finite simple-pole subtraction. Local analytic principal parts are patched
at the finitely many poles to give an analytic remainder. This is a proved
complex-analytic lemma, rather than a postulated explicit formula.
-/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology
open PaperARectanglePoleKernel PaperARectangleDecomposition PaperARectangleResidues

namespace PaperAFiniteRectangleResidue

theorem finitePrincipalSum_analyticAt (S : Finset ℂ) (res : ℂ → ℂ) {x : ℂ}
    (hx : ∀ p ∈ S, x ≠ p) :
    AnalyticAt ℂ (fun z => ∑ p ∈ S, res p / (z - p)) x := by
  apply Finset.analyticAt_fun_sum
  intro p hp
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (hx p hp))

set_option maxHeartbeats 1500000 in
/-- Subtract all finitely many principal parts and fill their removable values analytically. -/
theorem finitePrincipalParts_regularization (S : Finset ℂ) (res : ℂ → ℂ)
    (f : ℂ → ℂ) (U : Set ℂ)
    (hAway : ∀ x ∈ U, x ∉ S → AnalyticAt ℂ f x)
    (hPrincipal : ∀ p ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = res p / (z - p) + g z) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R U ∧
      ∀ z : ℂ, z ∉ S → R z = f z - ∑ p ∈ S, res p / (z - p) := by
  classical
  let g : ℂ → ℂ → ℂ := fun p =>
    if hp : p ∈ S then Classical.choose (hPrincipal p hp) else 0
  have hg : ∀ p ∈ S, AnalyticAt ℂ (g p) p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = res p / (z - p) + g p z := by
    intro p hp
    simpa only [g, dite_eq_left hp] using Classical.choose_spec (hPrincipal p hp)
  let R : ℂ → ℂ := fun z => if z ∈ S then
    g z z - ∑ p ∈ S.erase z, res p / (z - p)
    else f z - ∑ p ∈ S, res p / (z - p)
  refine ⟨R, ?_, ?_⟩
  · intro x hx
    by_cases hxS : x ∈ S
    · have hOther : ∀ᶠ z in 𝓝 x, z ∉ S.erase x :=
        (S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have hPunctured : R =ᶠ[𝓝[≠] x]
          fun z => g x z - ∑ p ∈ S.erase x, res p / (z - p) := by
        filter_upwards [(hg x hxS).2, hOther.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with z hz hOtherZ hzx
        have hzS : z ∉ S := by
          intro hzS
          exact hOtherZ (Finset.mem_erase.mpr ⟨hzx, hzS⟩)
        rw [show R z = f z - ∑ p ∈ S, res p / (z - p) by simp only [R, ite_eq_right hzS],
          ← Finset.add_sum_erase S (fun p => res p / (z - p)) hxS, hz]
        ring
      have hNear : R =ᶠ[𝓝 x] fun z => g x z - ∑ p ∈ S.erase x, res p / (z - p) :=
        eventuallyEq_nhds_of_eventuallyEq_nhdsNE hPunctured (by simp only [R, ite_eq_left hxS])
      have hOtherAnalytic := finitePrincipalSum_analyticAt (S.erase x) res
        (fun p hp => (Finset.mem_erase.mp hp).1.symm)
      exact ((hg x hxS).1.sub hOtherAnalytic).congr hNear.symm
    · have hOther : ∀ᶠ z in 𝓝 x, z ∉ S :=
        S.finite_toSet.isClosed.isOpen_compl.mem_nhds hxS
      have hNear : R =ᶠ[𝓝 x] fun z => f z - ∑ p ∈ S, res p / (z - p) := by
        filter_upwards [hOther] with z hz
        simp only [R, ite_eq_right hz]
      have hSum := finitePrincipalSum_analyticAt (x := x) S res
        (fun p hp hxp => hxS (hxp.symm ▸ hp))
      exact ((hAway x hx hxS).sub hSum).congr hNear.symm
  · intro z hz
    simp only [R, ite_eq_right hz]

def BoundaryIntegrable (f : ℂ → ℂ) (a b c d : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume a b ∧
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume a b ∧
      IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume c d ∧
        IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume c d

theorem BoundaryIntegrable.const_mul {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : BoundaryIntegrable f a b c d) (v : ℂ) :
    BoundaryIntegrable (fun z => v * f z) a b c d :=
  ⟨hf.1.const_mul v, hf.2.1.const_mul v, hf.2.2.1.const_mul v, hf.2.2.2.const_mul v⟩

theorem BoundaryIntegrable.sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {a b c d : ℝ}
    (hf : ∀ i ∈ S, BoundaryIntegrable (f i) a b c d) :
    BoundaryIntegrable (fun z => ∑ i ∈ S, f i z) a b c d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (IntervalIntegrable.sum S (fun i hi => (hf i hi).1)).congr_ae
      (Filter.Eventually.of_forall fun x => by simp only [Finset.sum_apply])
  · exact (IntervalIntegrable.sum S (fun i hi => (hf i hi).2.1)).congr_ae
      (Filter.Eventually.of_forall fun x => by simp only [Finset.sum_apply])
  · exact (IntervalIntegrable.sum S (fun i hi => (hf i hi).2.2.1)).congr_ae
      (Filter.Eventually.of_forall fun x => by simp only [Finset.sum_apply])
  · exact (IntervalIntegrable.sum S (fun i hi => (hf i hi).2.2.2)).congr_ae
      (Filter.Eventually.of_forall fun x => by simp only [Finset.sum_apply])

theorem boundaryIntegrable_of_analyticOnNhd {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : AnalyticOnNhd ℂ f (uIcc a b ×ℂ uIcc c d)) : BoundaryIntegrable f a b c d := by
  have hC := hf.continuousOn
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ContinuousOn.intervalIntegrable
    apply hC.comp (by fun_prop)
    intro x hx
    rw [mem_reProdIm]
    simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
      add_im, mul_I_im, zero_add] using
      (show x ∈ uIcc a b ∧ c ∈ uIcc c d from ⟨hx, left_mem_uIcc⟩)
  · apply ContinuousOn.intervalIntegrable
    apply hC.comp (by fun_prop)
    intro x hx
    rw [mem_reProdIm]
    simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
      add_im, mul_I_im, zero_add] using
      (show x ∈ uIcc a b ∧ d ∈ uIcc c d from ⟨hx, right_mem_uIcc⟩)
  · apply ContinuousOn.intervalIntegrable
    apply hC.comp (by fun_prop)
    intro y hy
    rw [mem_reProdIm]
    simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
      add_im, mul_I_im, zero_add] using
      (show b ∈ uIcc a b ∧ y ∈ uIcc c d from ⟨right_mem_uIcc, hy⟩)
  · apply ContinuousOn.intervalIntegrable
    apply hC.comp (by fun_prop)
    intro y hy
    rw [mem_reProdIm]
    simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
      add_im, mul_I_im, zero_add] using
      (show a ∈ uIcc a b ∧ y ∈ uIcc c d from ⟨left_mem_uIcc, hy⟩)

theorem realBoundary_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : BoundaryIntegrable f a b c d) (hg : BoundaryIntegrable g a b c d) :
    realBoundary (fun z => f z + g z) a b c d =
      realBoundary f a b c d + realBoundary g a b c d := by
  unfold realBoundary
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem realBoundary_const_mul (f : ℂ → ℂ) (v : ℂ) (a b c d : ℝ) :
    realBoundary (fun z => v * f z) a b c d = v * realBoundary f a b c d := by
  unfold realBoundary
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem realBoundary_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (a b c d : ℝ)
    (hf : ∀ i ∈ S, BoundaryIntegrable (f i) a b c d) :
    realBoundary (fun z => ∑ i ∈ S, f i z) a b c d = ∑ i ∈ S, realBoundary (f i) a b c d := by
  unfold realBoundary
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).1),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).2.2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).2.2.2)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem realBoundary_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (hBottom : ∀ x ∈ uIcc a b, f ((x : ℂ) + (c : ℂ) * I) = g ((x : ℂ) + (c : ℂ) * I))
    (hTop : ∀ x ∈ uIcc a b, f ((x : ℂ) + (d : ℂ) * I) = g ((x : ℂ) + (d : ℂ) * I))
    (hRight : ∀ y ∈ uIcc c d, f ((b : ℂ) + (y : ℂ) * I) = g ((b : ℂ) + (y : ℂ) * I))
    (hLeft : ∀ y ∈ uIcc c d, f ((a : ℂ) + (y : ℂ) * I) = g ((a : ℂ) + (y : ℂ) * I)) :
    realBoundary f a b c d = realBoundary g a b c d := by
  unfold realBoundary
  rw [intervalIntegral.integral_congr hBottom, intervalIntegral.integral_congr hTop,
    intervalIntegral.integral_congr hRight, intervalIntegral.integral_congr hLeft]

set_option maxHeartbeats 2000000 in
/-- Finite residue theorem for the shared positively oriented rectangle boundary. -/
theorem realBoundary_finite_residue (S : Finset ℂ) (res : ℂ → ℂ) (f : ℂ → ℂ)
    (a b c d : ℝ)
    (hInside : ∀ p ∈ S, p.re ∈ Ioo a b ∧ p.im ∈ Ioo c d)
    (hAway : ∀ x ∈ uIcc a b ×ℂ uIcc c d, x ∉ S → AnalyticAt ℂ f x)
    (hPrincipal : ∀ p ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ z in 𝓝[≠] p, f z = res p / (z - p) + g z) :
    realBoundary f a b c d = ((2 * Real.pi : ℂ) * I) * ∑ p ∈ S, res p := by
  classical
  obtain ⟨R, hR, hEq⟩ := finitePrincipalParts_regularization S res f _ hAway hPrincipal
  have hRInt := boundaryIntegrable_of_analyticOnNhd hR
  have hPoleInt : ∀ p ∈ S, BoundaryIntegrable (fun z => res p / (z - p)) a b c d := by
    intro p hp
    have hIn := hInside p hp
    have hInv : BoundaryIntegrable (fun z => (z - p)⁻¹) a b c d :=
      ⟨(reciprocal_horizontal_continuous p c (by linarith [hIn.2.1])).intervalIntegrable _ _,
        (reciprocal_horizontal_continuous p d (by linarith [hIn.2.2])).intervalIntegrable _ _,
        (reciprocal_vertical_continuous p b (by linarith [hIn.1.2])).intervalIntegrable _ _,
        (reciprocal_vertical_continuous p a (by linarith [hIn.1.1])).intervalIntegrable _ _⟩
    simpa only [div_eq_mul_inv] using hInv.const_mul (res p)
  have hSumInt := BoundaryIntegrable.sum S hPoleInt
  have hRzero : realBoundary R a b c d = 0 :=
    realBoundary_eq_zero_of_differentiableOn R a b c d
      (fun x hx => (hR x hx).differentiableAt.differentiableWithinAt)
  have hPoint : ∀ z : ℂ, z ∉ S → f z = R z + ∑ p ∈ S, res p / (z - p) := by
    intro z hz
    have h := hEq z hz
    linear_combination -h
  have hBoundary : realBoundary f a b c d =
      realBoundary (fun z => R z + ∑ p ∈ S, res p / (z - p)) a b c d := by
    apply realBoundary_congr
    · intro x _
      apply hPoint
      intro hxS
      have h := (hInside _ hxS).2.1
      simp at h
    · intro x _
      apply hPoint
      intro hxS
      have h := (hInside _ hxS).2.2
      simp at h
    · intro y _
      apply hPoint
      intro hyS
      have h := (hInside _ hyS).1.2
      simp at h
    · intro y _
      apply hPoint
      intro hyS
      have h := (hInside _ hyS).1.1
      simp at h
  rw [hBoundary, realBoundary_add hRInt hSumInt, hRzero, zero_add,
    realBoundary_sum S (fun p z => res p / (z - p)) a b c d hPoleInt]
  calc
    (∑ p ∈ S, realBoundary (fun z => res p / (z - p)) a b c d) =
        ∑ p ∈ S, res p * ((2 * Real.pi : ℂ) * I) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [div_eq_mul_inv]
      rw [realBoundary_const_mul, realBoundary_pole_integral p a b c d
        (hInside p hp).1.1 (hInside p hp).1.2 (hInside p hp).2.1 (hInside p hp).2.2]
    _ = ((2 * Real.pi : ℂ) * I) * ∑ p ∈ S, res p := by rw [← Finset.sum_mul]; ring

end PaperAFiniteRectangleResidue

#check PaperAFiniteRectangleResidue.finitePrincipalSum_analyticAt
#print axioms PaperAFiniteRectangleResidue.finitePrincipalSum_analyticAt
#check PaperAFiniteRectangleResidue.finitePrincipalParts_regularization
#print axioms PaperAFiniteRectangleResidue.finitePrincipalParts_regularization
#check PaperAFiniteRectangleResidue.BoundaryIntegrable.const_mul
#print axioms PaperAFiniteRectangleResidue.BoundaryIntegrable.const_mul
#check PaperAFiniteRectangleResidue.BoundaryIntegrable.sum
#print axioms PaperAFiniteRectangleResidue.BoundaryIntegrable.sum
#check PaperAFiniteRectangleResidue.boundaryIntegrable_of_analyticOnNhd
#print axioms PaperAFiniteRectangleResidue.boundaryIntegrable_of_analyticOnNhd
#check PaperAFiniteRectangleResidue.realBoundary_add
#print axioms PaperAFiniteRectangleResidue.realBoundary_add
#check PaperAFiniteRectangleResidue.realBoundary_const_mul
#print axioms PaperAFiniteRectangleResidue.realBoundary_const_mul
#check PaperAFiniteRectangleResidue.realBoundary_sum
#print axioms PaperAFiniteRectangleResidue.realBoundary_sum
#check PaperAFiniteRectangleResidue.realBoundary_congr
#print axioms PaperAFiniteRectangleResidue.realBoundary_congr
#check PaperAFiniteRectangleResidue.realBoundary_finite_residue
#print axioms PaperAFiniteRectangleResidue.realBoundary_finite_residue
