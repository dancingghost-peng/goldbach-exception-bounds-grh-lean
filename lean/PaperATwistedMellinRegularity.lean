import PaperATwistedFourierDerivative
import PaperAFourierMomentDerivative

/-! Actual vertical Mellin derivatives and the regularity needed for sampling. -/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped FourierTransform

namespace GoldbachAudit.PaperA

def paperTwistedMellinVerticalDerivative (sigma B t : ℝ) : ℂ :=
  -I * 𝓕 (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysical sigma B v)
    (t / (2 * Real.pi))

theorem paperTwistedMellin_vertical_hasDerivAt (sigma B : ℝ)
    (hg : Integrable (paperTwistedMellinPhysical sigma B))
    (hvg : Integrable (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysical sigma B v))
    (t : ℝ) :
    HasDerivAt (fun t : ℝ => paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I))
      (paperTwistedMellinVerticalDerivative sigma B t) t := by
  simpa only [paperTwistedMellin_eq_fourier, paperTwistedMellinVerticalDerivative] using
    actualFourierTrace_hasDerivAt hg hvg t

theorem paperTwistedMellin_vertical_deriv_eq (sigma B : ℝ)
    (hg : Integrable (paperTwistedMellinPhysical sigma B))
    (hvg : Integrable (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysical sigma B v)) :
    deriv (fun t : ℝ => paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)) =
      paperTwistedMellinVerticalDerivative sigma B := by
  funext t
  exact (paperTwistedMellin_vertical_hasDerivAt sigma B hg hvg t).deriv

theorem paperTwistedMellin_vertical_contDiff (sigma B : ℝ)
    (hg : Integrable (paperTwistedMellinPhysical sigma B))
    (hvg : Integrable (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysical sigma B v)) :
    ContDiff ℝ 1 (fun t : ℝ => paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)) := by
  simpa only [paperTwistedMellin_eq_fourier] using actualFourierTrace_contDiff_one hg hvg

theorem paperTwistedPhysical_moment_fourier_derivative {sigma : ℝ} (hSigma : 0 < sigma)
    (B : ℝ)
    (hg : Integrable (paperTwistedMellinPhysical sigma B))
    (hh : Integrable (paperTwistedMellinPhysicalDerivative sigma B))
    (hvg : Integrable (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysical sigma B v))
    (hvh : Integrable (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysicalDerivative sigma B v))
    (xi : ℝ) :
    𝓕 (fun v : ℝ => paperTwistedMellinPhysical sigma B v +
        (v : ℂ) * paperTwistedMellinPhysicalDerivative sigma B v) xi =
      ((2 * Real.pi * xi : ℝ) : ℂ) * I *
        𝓕 (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysical sigma B v) xi :=
  actualFourier_moment_derivative hg hh hvg hvh
    (paperTwistedPhysical_fourier_derivative_frequency hSigma B) xi

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperTwistedMellin_vertical_hasDerivAt
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_vertical_hasDerivAt
#check GoldbachAudit.PaperA.paperTwistedMellin_vertical_deriv_eq
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_vertical_deriv_eq
#check GoldbachAudit.PaperA.paperTwistedMellin_vertical_contDiff
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_vertical_contDiff
#check GoldbachAudit.PaperA.paperTwistedPhysical_moment_fourier_derivative
#print axioms GoldbachAudit.PaperA.paperTwistedPhysical_moment_fourier_derivative
