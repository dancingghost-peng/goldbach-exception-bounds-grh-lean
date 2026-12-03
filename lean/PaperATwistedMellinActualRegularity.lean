import PaperATwistedMellinRegularity
import PaperAMellinPhysicalBase

/-! Closed regularity statements: the actual Paper A weights discharge all L1 hypotheses. -/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped FourierTransform

namespace GoldbachAudit.PaperA

theorem paperTwistedMellin_actual_vertical_hasDerivAt {sigma : ℝ}
    (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B t : ℝ) :
    HasDerivAt (fun t : ℝ => paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I))
      (paperTwistedMellinVerticalDerivative sigma B t) t :=
  paperTwistedMellin_vertical_hasDerivAt sigma B
    (paperTwistedMellinPhysical_integrable hs0 hs1 B)
    (paperTwistedMellinPhysical_moment_integrable hs0 hs1 B) t

theorem paperTwistedMellin_actual_vertical_deriv_eq {sigma : ℝ}
    (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    deriv (fun t : ℝ => paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)) =
      paperTwistedMellinVerticalDerivative sigma B :=
  paperTwistedMellin_vertical_deriv_eq sigma B
    (paperTwistedMellinPhysical_integrable hs0 hs1 B)
    (paperTwistedMellinPhysical_moment_integrable hs0 hs1 B)

theorem paperTwistedMellin_actual_vertical_contDiff {sigma : ℝ}
    (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)) :=
  paperTwistedMellin_vertical_contDiff sigma B
    (paperTwistedMellinPhysical_integrable hs0 hs1 B)
    (paperTwistedMellinPhysical_moment_integrable hs0 hs1 B)

theorem paperTwistedPhysical_actual_moment_fourier_derivative {sigma : ℝ}
    (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B xi : ℝ) :
    𝓕 (paperTwistedMellinPhysicalMomentDerivative sigma B) xi =
      ((2 * Real.pi * xi : ℝ) : ℂ) * I *
        𝓕 (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysical sigma B v) xi :=
  paperTwistedPhysical_moment_fourier_derivative (by linarith) B
    (paperTwistedMellinPhysical_integrable hs0 hs1 B)
    (paperTwistedMellinPhysicalDerivative_integrable hs0 hs1 B)
    (paperTwistedMellinPhysical_moment_integrable hs0 hs1 B)
    (paperTwistedMellinPhysicalDerivative_moment_integrable hs0 hs1 B) xi

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperTwistedMellin_actual_vertical_hasDerivAt
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_actual_vertical_hasDerivAt
#check GoldbachAudit.PaperA.paperTwistedMellin_actual_vertical_deriv_eq
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_actual_vertical_deriv_eq
#check GoldbachAudit.PaperA.paperTwistedMellin_actual_vertical_contDiff
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_actual_vertical_contDiff
#check GoldbachAudit.PaperA.paperTwistedPhysical_actual_moment_fourier_derivative
#print axioms GoldbachAudit.PaperA.paperTwistedPhysical_actual_moment_fourier_derivative
