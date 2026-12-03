import GoldbachAudit.PaperAWeight
import GoldbachAudit.PaperAPrimeSum
import GoldbachAudit.PaperAAmplitude
import GoldbachAudit.PaperAFourier
import GoldbachAudit.PaperAEnergy
import GoldbachAudit.PaperAPrimePower

/-!
Assembly for Paper A's actual compactly supported Mangoldt sum. The residual
is a Fourier coefficient of S² − P². The convolution calculation and
Parseval are discharged in Lean. The final entry point also discharges the
quantitative prime-power loss. The truncated singular-series estimate,
model tail, arc bounds and separate function-energy budgets are explicit inputs.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace GoldbachAudit.PaperA

/-- The paper's residual, using its actual Mangoldt sum and a major-arc model P. -/
def paperResidual (X : ℝ) (P : AddCircle (1 : ℝ) → ℂ) (n : ℤ) : ℝ :=
  (fourierCoeff (fun t => mangoldtSum X t ^ 2 - P t ^ 2) n).re

/-- Signed residual amplitude on true exceptions. The continuous main term
uses the paper's actual weight convolution, whose lower bound is proved. -/
theorem paperResidual_amplitude {X : ℝ} (hX : 0 < X)
    (P : AddCircle (1 : ℝ) → ℂ) (hP : MemLp P 4 AddCircle.haarAddCircle)
    (singular tail primeLoss : ℕ → ℝ)
    (hSeries : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      (13 / 10 : ℝ) ≤ singular n)
    (hTail : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ‖fourierCoeff (fun t => P t ^ 2) (n : ℤ) -
        ((paperMainTerm X (n : ℝ) * singular n : ℝ) : ℂ)‖ ≤ tail n)
    (hPrime : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ¬ GoldbachAudit.Reduction.Represents n →
      (fourierCoeff (fun t => mangoldtSum X t ^ 2) (n : ℤ)).re ≤ primeLoss n)
    (hLoss : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      tail n + primeLoss n ≤ (87 / 1000000 : ℝ) * X)
    (n : ℕ) (hnX : X < (n : ℝ)) (hn2X : (n : ℝ) ≤ 2 * X)
    (hnEven : Even n) (hnException : ¬ GoldbachAudit.Reduction.Represents n) :
    (974913 / 1000000 : ℝ) * X ≤ -paperResidual X P n := by
  unfold paperResidual
  rw [fourierCoeff_square_sub_square (mangoldtSum X) P (mangoldtSum_memLp X 4) hP]
  exact amplitudeFromCoefficientEstimates hX.le
    (paperMainTerm_lower hX hnX.le hn2X)
    (hSeries n hnX hn2X hnEven) (hTail n hnX hn2X hnEven)
    (hPrime n hnX hn2X hnEven hnException) (hLoss n hnX hn2X hnEven)

/-- All three bounds for the actual residual. Square summability follows
from L⁴ bounds on S and P, and its energy follows from Parseval. -/
theorem paperResidual_fourierBounds {X : ℝ} (hX : 0 < X)
    (P : AddCircle (1 : ℝ) → ℂ) (hP : MemLp P 4 AddCircle.haarAddCircle)
    (singular tail primeLoss : ℕ → ℝ)
    (hSeries : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      (13 / 10 : ℝ) ≤ singular n)
    (hTail : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ‖fourierCoeff (fun t => P t ^ 2) (n : ℤ) -
        ((paperMainTerm X (n : ℝ) * singular n : ℝ) : ℂ)‖ ≤ tail n)
    (hPrime : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ¬ GoldbachAudit.Reduction.Represents n →
      (fourierCoeff (fun t => mangoldtSum X t ^ 2) (n : ℤ)).re ≤ primeLoss n)
    (hLoss : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      tail n + primeLoss n ≤ (87 / 1000000 : ℝ) * X)
    (hIntegral :
      (∫ t : AddCircle (1 : ℝ), ‖mangoldtSum X t ^ 2 - P t ^ 2‖ ^ 2
        ∂AddCircle.haarAddCircle) ≤
          (16827751 / 3860 : ℝ) * (Real.sqrt X * Real.log X ^ 3) * X ^ 2) :
    DyadicFourierBounds X (paperResidual X P) where
  amplitude := paperResidual_amplitude hX P hP singular tail primeLoss
    hSeries hTail hPrime hLoss
  summable := square_sub_square_fourier_summable (mangoldtSum X) P
    (mangoldtSum_memLp X 4) hP
  energy := (re_fourierCoeff_energy_le _
    (square_sub_square_memLp_two (mangoldtSum X) P (mangoldtSum_memLp X 4) hP)).trans
      hIntegral

/-- Paper A's bound on the true Goldbach exceptions, with the remaining
analytic estimates exposed and the paper's actual Fourier residual fixed. -/
theorem dyadicCountFromPaperEstimates {X : ℝ} (hX : 0 < X)
    (P : AddCircle (1 : ℝ) → ℂ) (hP : MemLp P 4 AddCircle.haarAddCircle)
    (singular tail primeLoss : ℕ → ℝ)
    (hSeries : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      (13 / 10 : ℝ) ≤ singular n)
    (hTail : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ‖fourierCoeff (fun t => P t ^ 2) (n : ℤ) -
        ((paperMainTerm X (n : ℝ) * singular n : ℝ) : ℂ)‖ ≤ tail n)
    (hPrime : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ¬ GoldbachAudit.Reduction.Represents n →
      (fourierCoeff (fun t => mangoldtSum X t ^ 2) (n : ℤ)).re ≤ primeLoss n)
    (hLoss : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      tail n + primeLoss n ≤ (87 / 1000000 : ℝ) * X)
    (hIntegral :
      (∫ t : AddCircle (1 : ℝ), ‖mangoldtSum X t ^ 2 - P t ^ 2‖ ^ 2
        ∂AddCircle.haarAddCircle) ≤
          (16827751 / 3860 : ℝ) * (Real.sqrt X * Real.log X ^ 3) * X ^ 2) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ := by
  have bounds := paperResidual_fourierBounds hX P hP singular tail primeLoss
    hSeries hTail hPrime hLoss hIntegral
  exact dyadicCountFromFourierBounds hX (paperResidual X P)
    bounds.amplitude bounds.summable bounds.energy

/-- Assemble the actual paper from the major/minor pointwise bounds and
the separate S and P energies. The residual energy estimate is proved
internally by completion of a square, integration and Parseval. -/
theorem dyadicCountFromArcEstimates {X : ℝ} (hX : 1 ≤ X)
    (P : AddCircle (1 : ℝ) → ℂ) (hP : MemLp P 4 AddCircle.haarAddCircle)
    (singular tail primeLoss : ℕ → ℝ)
    (hSeries : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      (13 / 10 : ℝ) ≤ singular n)
    (hTail : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ‖fourierCoeff (fun t => P t ^ 2) (n : ℤ) -
        ((paperMainTerm X (n : ℝ) * singular n : ℝ) : ℂ)‖ ≤ tail n)
    (hPrime : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ¬ GoldbachAudit.Reduction.Represents n →
      (fourierCoeff (fun t => mangoldtSum X t ^ 2) (n : ℤ)).re ≤ primeLoss n)
    (hLoss : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      tail n + primeLoss n ≤ (87 / 1000000 : ℝ) * X)
    (hArc : ∀ᵐ t ∂AddCircle.haarAddCircle,
      ‖mangoldtSum X t - P t‖ ^ 2 ≤ 15 * (X * Real.sqrt X * Real.log X ^ 2) ∨
        (P t = 0 ∧ ‖mangoldtSum X t‖ ^ 2 ≤
          1945 * (X * Real.sqrt X * Real.log X ^ 2)))
    (hSEnergy :
      (∫ t : AddCircle (1 : ℝ), ‖mangoldtSum X t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        (89 / 40 : ℝ) * (X * Real.log X))
    (hPEnergy :
      (∫ t : AddCircle (1 : ℝ), ‖P t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        (211 / 100 : ℝ) * (X * Real.log X)) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ := by
  exact dyadicCountFromPaperEstimates (by linarith : 0 < X) P hP singular tail primeLoss
    hSeries hTail hPrime hLoss
    (residualIntegralEnergyAtScale (mangoldtSum X) P (mangoldtSum_memLp X 4) hP
      hX hArc hSEnergy hPEnergy)

/-- The actual paper estimate with the prime-power loss discharged.
Only the remaining major-arc, singular-series, and analytic energy inputs
are supplied by the caller. -/
theorem dyadicCountWithPrimePowerBound {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (P : AddCircle (1 : ℝ) → ℂ) (hP : MemLp P 4 AddCircle.haarAddCircle)
    (singular tail : ℕ → ℝ)
    (hSeries : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      (13 / 10 : ℝ) ≤ singular n)
    (hTail : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ‖fourierCoeff (fun t => P t ^ 2) (n : ℤ) -
        ((paperMainTerm X (n : ℝ) * singular n : ℝ) : ℂ)‖ ≤ tail n)
    (hLoss : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      tail n + 2 * Real.sqrt (2 * X) * Real.log (2 * X) ^ 2 ≤
        (87 / 1000000 : ℝ) * X)
    (hArc : ∀ᵐ t ∂AddCircle.haarAddCircle,
      ‖mangoldtSum X t - P t‖ ^ 2 ≤ 15 * (X * Real.sqrt X * Real.log X ^ 2) ∨
        (P t = 0 ∧ ‖mangoldtSum X t‖ ^ 2 ≤
          1945 * (X * Real.sqrt X * Real.log X ^ 2)))
    (hSEnergy :
      (∫ t : AddCircle (1 : ℝ), ‖mangoldtSum X t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        (89 / 40 : ℝ) * (X * Real.log X))
    (hPEnergy :
      (∫ t : AddCircle (1 : ℝ), ‖P t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        (211 / 100 : ℝ) * (X * Real.log X)) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ := by
  have hX1 : 1 ≤ X := by linarith
  apply dyadicCountFromArcEstimates hX1 P hP singular tail
    (fun _n => 2 * Real.sqrt (2 * X) * Real.log (2 * X) ^ 2)
    hSeries hTail ?_ hLoss hArc hSEnergy hPEnergy
  intro n hnX hn2X _hnEven hnException
  have hn2 : 2 ≤ n := by
    have hn1 : (1 : ℝ) < n := hX1.trans_lt hnX
    exact_mod_cast hn1
  exact primePowerCoefficient_dyadic_le (by linarith) n hn2 hn2X hnException

end GoldbachAudit.PaperA
