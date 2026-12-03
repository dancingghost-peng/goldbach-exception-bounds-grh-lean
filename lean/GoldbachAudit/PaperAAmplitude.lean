import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The signed amplitude step in Paper A.  The major-arc coefficient `C` is
compared with the real main term `J * singular`.  The prime-power coefficient
`A` has only a real-part upper bound, so the result also applies before
proving that the Fourier coefficients are real.

The analytic estimates on the convolution, singular series, arc tail and
prime powers remain explicit hypotheses.
-/

set_option autoImplicit false

namespace GoldbachAudit.PaperA

/-- The convolution lower bound and the truncated singular-series lower
bound give the main coefficient used at a Goldbach exception. -/
theorem mainTermLowerBound {X J singular : ℝ} (hX : 0 ≤ X)
    (hJ : (3 / 4 : ℝ) * X ≤ J) (hSingular : (13 / 10 : ℝ) ≤ singular) :
    (39 / 40 : ℝ) * X ≤ J * singular := by
  have hSingularNonneg : 0 ≤ singular := by linarith
  have hFirst := mul_le_mul_of_nonneg_right hJ hSingularNonneg
  have hSecond := mul_le_mul_of_nonneg_left hSingular
    (show 0 ≤ (3 / 4 : ℝ) * X by positivity)
  nlinarith only [hFirst, hSecond]

/-- A complex tail estimate gives a lower bound for the real part of the
major-arc coefficient. -/
theorem majorCoefficientRealLowerBound {C : ℂ} {mainTerm tail : ℝ}
    (hTail : ‖C - (mainTerm : ℂ)‖ ≤ tail) :
    mainTerm - tail ≤ C.re := by
  have hReal : |C.re - mainTerm| ≤ tail := by
    simpa using (Complex.abs_re_le_norm (C - (mainTerm : ℂ))).trans hTail
  have hLower := (abs_le.mp hReal).1
  linarith only [hLower]

/-- The actual coefficient difference has the required signed amplitude,
given the convolution, singular series, tail and prime-power estimates. -/
theorem amplitudeFromCoefficientEstimates
    {X J singular tail primeLoss : ℝ} {A C : ℂ}
    (hX : 0 ≤ X) (hJ : (3 / 4 : ℝ) * X ≤ J)
    (hSingular : (13 / 10 : ℝ) ≤ singular)
    (hTail : ‖C - (J * singular : ℝ)‖ ≤ tail)
    (hPrimePower : A.re ≤ primeLoss)
    (hLoss : tail + primeLoss ≤ (87 / 1000000 : ℝ) * X) :
    (974913 / 1000000 : ℝ) * X ≤ -(A - C).re := by
  have hMain := mainTermLowerBound hX hJ hSingular
  have hMajor := majorCoefficientRealLowerBound hTail
  simp only [Complex.sub_re]
  linarith only [hMain, hMajor, hPrimePower, hLoss]

end GoldbachAudit.PaperA
