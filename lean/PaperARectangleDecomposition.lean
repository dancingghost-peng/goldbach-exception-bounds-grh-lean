import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
Rectangle boundary algebra and deformation around one pole. The coordinate
expression is definitionally the same boundary expression used by Mathlib
and by PaperARectanglePoleKernel.rectangleBoundary.
-/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set

namespace PaperARectangleDecomposition

def realBoundary (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
    (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
      I * (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I))

theorem integral_three_adjacent (f : ℝ → ℂ) (hf : Continuous f) (a x1 x2 b : ℝ) :
    ((∫ x in a..x1, f x) + ∫ x in x1..x2, f x) + ∫ x in x2..b, f x =
      ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

set_option maxHeartbeats 1000000 in
/-- Four rectangles tile the region between an outer and an inner rectangle. -/
theorem realBoundary_annulus_decomposition (f : ℂ → ℂ) (a b c d x1 x2 y1 y2 : ℝ)
    (hy1 : Continuous (fun x : ℝ => f ((x : ℂ) + (y1 : ℂ) * I)))
    (hy2 : Continuous (fun x : ℝ => f ((x : ℂ) + (y2 : ℂ) * I)))
    (ha : Continuous (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)))
    (hb : Continuous (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I))) :
    realBoundary f a b c d - realBoundary f x1 x2 y1 y2 =
      realBoundary f a b c y1 + realBoundary f a b y2 d +
        realBoundary f a x1 y1 y2 + realBoundary f x2 b y1 y2 := by
  have hY1 := integral_three_adjacent (fun x : ℝ => f ((x : ℂ) + (y1 : ℂ) * I)) hy1 a x1 x2 b
  have hY2 := integral_three_adjacent (fun x : ℝ => f ((x : ℂ) + (y2 : ℂ) * I)) hy2 a x1 x2 b
  have hA := integral_three_adjacent (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) ha c y1 y2 d
  have hB := integral_three_adjacent (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) hb c y1 y2 d
  unfold realBoundary
  linear_combination -hY1 + hY2 + I * hA - I * hB

/-- Mathlib's Cauchy--Goursat theorem in the shared real-coordinate boundary notation. -/
theorem realBoundary_eq_zero_of_differentiableOn (f : ℂ → ℂ) (a b c d : ℝ)
    (hf : DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc c d)) : realBoundary f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I) (by simpa using hf)
  simpa only [realBoundary, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
    add_im, mul_I_im, zero_add, smul_eq_mul] using h

/-- An inverse linear factor is holomorphic on every rectangle avoiding its pole. -/
theorem realBoundary_inv_eq_zero_of_avoids (rho : ℂ) (a b c d : ℝ)
    (hAvoid : ∀ z ∈ uIcc a b ×ℂ uIcc c d, z ≠ rho) :
    realBoundary (fun z => (z - rho)⁻¹) a b c d = 0 := by
  apply realBoundary_eq_zero_of_differentiableOn
  intro z hz
  exact ((differentiableAt_id.sub_const rho).inv
    (sub_ne_zero.mpr (hAvoid z hz))).differentiableWithinAt

theorem reciprocal_horizontal_continuous (rho : ℂ) (y : ℝ) (hy : y ≠ rho.im) :
    Continuous (fun x : ℝ => (((x : ℂ) + (y : ℂ) * I) - rho)⁻¹) := by
  have hBase : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I) - rho) := by fun_prop
  have hNe : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) - rho ≠ 0 := by
    intro x h
    have hIm := congrArg Complex.im h
    simp only [sub_im, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, zero_im] at hIm
    apply hy
    linarith
  exact (hBase.inv₀ hNe).congr (fun _ => rfl)

theorem reciprocal_vertical_continuous (rho : ℂ) (x : ℝ) (hx : x ≠ rho.re) :
    Continuous (fun y : ℝ => (((x : ℂ) + (y : ℂ) * I) - rho)⁻¹) := by
  have hBase : Continuous (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I) - rho) := by fun_prop
  have hNe : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) - rho ≠ 0 := by
    intro y h
    have hRe := congrArg Complex.re h
    simp only [sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, zero_re] at hRe
    apply hx
    linarith
  exact (hBase.inv₀ hNe).congr (fun _ => rfl)

theorem realBoundary_inv_eq_zero_of_outside (rho : ℂ) (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hOutside : d < rho.im ∨ rho.im < c ∨ b < rho.re ∨ rho.re < a) :
    realBoundary (fun z => (z - rho)⁻¹) a b c d = 0 := by
  apply realBoundary_inv_eq_zero_of_avoids
  intro z hz hzr
  subst z
  have hRect : rho.re ∈ Icc a b ∧ rho.im ∈ Icc c d := by
    simpa only [uIcc_of_le hab, uIcc_of_le hcd, mem_reProdIm] using hz
  rcases hOutside with h | h | h | h <;>
    linarith [hRect.1.1, hRect.1.2, hRect.2.1, hRect.2.2]

set_option maxHeartbeats 1000000 in
/-- Deform an arbitrary surrounding rectangle to any smaller surrounding rectangle. -/
theorem realBoundary_inv_eq_inner (rho : ℂ) (a b c d x1 x2 y1 y2 : ℝ)
    (ha : a ≤ x1) (hb : x2 ≤ b) (hc : c ≤ y1) (hd : y2 ≤ d)
    (hx1 : x1 < rho.re) (hx2 : rho.re < x2) (hy1 : y1 < rho.im) (hy2 : rho.im < y2) :
    realBoundary (fun z => (z - rho)⁻¹) a b c d =
      realBoundary (fun z => (z - rho)⁻¹) x1 x2 y1 y2 := by
  have hBottom := realBoundary_inv_eq_zero_of_outside rho a b c y1 (by linarith) hc (Or.inl hy1)
  have hTop := realBoundary_inv_eq_zero_of_outside rho a b y2 d (by linarith) hd
    (Or.inr (Or.inl hy2))
  have hLeft := realBoundary_inv_eq_zero_of_outside rho a x1 y1 y2 ha (by linarith)
    (Or.inr (Or.inr (Or.inl hx1)))
  have hRight := realBoundary_inv_eq_zero_of_outside rho x2 b y1 y2 hb (by linarith)
    (Or.inr (Or.inr (Or.inr hx2)))
  have h := realBoundary_annulus_decomposition (fun z => (z - rho)⁻¹) a b c d x1 x2 y1 y2
    (reciprocal_horizontal_continuous rho y1 (by linarith))
    (reciprocal_horizontal_continuous rho y2 (by linarith))
    (reciprocal_vertical_continuous rho a (by linarith))
    (reciprocal_vertical_continuous rho b (by linarith))
  rw [hBottom, hTop, hLeft, hRight] at h
  exact sub_eq_zero.mp (by simpa using h)

end PaperARectangleDecomposition

#check PaperARectangleDecomposition.integral_three_adjacent
#print axioms PaperARectangleDecomposition.integral_three_adjacent
#check PaperARectangleDecomposition.realBoundary_annulus_decomposition
#print axioms PaperARectangleDecomposition.realBoundary_annulus_decomposition
#check PaperARectangleDecomposition.realBoundary_eq_zero_of_differentiableOn
#print axioms PaperARectangleDecomposition.realBoundary_eq_zero_of_differentiableOn
#check PaperARectangleDecomposition.realBoundary_inv_eq_zero_of_avoids
#print axioms PaperARectangleDecomposition.realBoundary_inv_eq_zero_of_avoids
#check PaperARectangleDecomposition.reciprocal_horizontal_continuous
#print axioms PaperARectangleDecomposition.reciprocal_horizontal_continuous
#check PaperARectangleDecomposition.reciprocal_vertical_continuous
#print axioms PaperARectangleDecomposition.reciprocal_vertical_continuous
#check PaperARectangleDecomposition.realBoundary_inv_eq_zero_of_outside
#print axioms PaperARectangleDecomposition.realBoundary_inv_eq_zero_of_outside
#check PaperARectangleDecomposition.realBoundary_inv_eq_inner
#print axioms PaperARectangleDecomposition.realBoundary_inv_eq_inner
