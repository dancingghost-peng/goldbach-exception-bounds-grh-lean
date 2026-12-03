import PaperARectanglePoleKernel
import PaperARectangleDecomposition

/-!
The one-pole residue normalization for an arbitrary surrounding rectangle,
obtained from four Cauchy--Goursat rectangles and the verified centered square.
-/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set
open PaperARectanglePoleKernel PaperARectangleDecomposition

namespace PaperARectangleResidues

theorem rectangleBoundary_eq_realBoundary (f : ℂ → ℂ) (z w : ℂ) :
    rectangleBoundary f z w = realBoundary f z.re w.re z.im w.im := rfl

theorem realBoundary_centered_pole (rho : ℂ) {r : ℝ} (hr : 0 < r) :
    realBoundary (fun s : ℂ => (s - rho)⁻¹)
      (rho.re - r) (rho.re + r) (rho.im - r) (rho.im + r) = (2 * Real.pi : ℂ) * I := by
  simpa [rectangleBoundary, realBoundary] using centered_square_pole_integral rho hr

set_option maxHeartbeats 1000000 in
/-- The actual one-pole integral on every surrounding positively oriented rectangle. -/
theorem realBoundary_pole_integral (rho : ℂ) (a b c d : ℝ)
    (ha : a < rho.re) (hb : rho.re < b) (hc : c < rho.im) (hd : rho.im < d) :
    realBoundary (fun s : ℂ => (s - rho)⁻¹) a b c d = (2 * Real.pi : ℂ) * I := by
  let r : ℝ := min (min (rho.re - a) (b - rho.re)) (min (rho.im - c) (d - rho.im))
  have hr : 0 < r := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith))
  have hrA : r ≤ rho.re - a := (min_le_left _ _).trans (min_le_left _ _)
  have hrB : r ≤ b - rho.re := (min_le_left _ _).trans (min_le_right _ _)
  have hrC : r ≤ rho.im - c := (min_le_right _ _).trans (min_le_left _ _)
  have hrD : r ≤ d - rho.im := (min_le_right _ _).trans (min_le_right _ _)
  have hInner := realBoundary_inv_eq_inner rho a b c d
    (rho.re - r) (rho.re + r) (rho.im - r) (rho.im + r)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  exact hInner.trans (realBoundary_centered_pole rho hr)

theorem rectangleBoundary_pole_integral (rho z w : ℂ)
    (ha : z.re < rho.re) (hb : rho.re < w.re) (hc : z.im < rho.im) (hd : rho.im < w.im) :
    rectangleBoundary (fun s : ℂ => (s - rho)⁻¹) z w = (2 * Real.pi : ℂ) * I := by
  rw [rectangleBoundary_eq_realBoundary]
  exact realBoundary_pole_integral rho z.re w.re z.im w.im ha hb hc hd

end PaperARectangleResidues

#check PaperARectangleResidues.rectangleBoundary_eq_realBoundary
#print axioms PaperARectangleResidues.rectangleBoundary_eq_realBoundary
#check PaperARectangleResidues.realBoundary_centered_pole
#print axioms PaperARectangleResidues.realBoundary_centered_pole
#check PaperARectangleResidues.realBoundary_pole_integral
#print axioms PaperARectangleResidues.realBoundary_pole_integral
#check PaperARectangleResidues.rectangleBoundary_pole_integral
#print axioms PaperARectangleResidues.rectangleBoundary_pole_integral
