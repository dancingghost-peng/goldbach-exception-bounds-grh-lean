import GoldbachAudit.PaperAFourier
import Mathlib.Tactic.Ring

/-!
Integral energy for the actual difference of squares in Paper A.  The
major-arc and minor-arc pointwise estimates and the separate L² budgets
remain analytic inputs.  Completion of a square allows their integration
without introducing a measurable arc partition.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace GoldbachAudit.PaperA

/-- The numerical quadratic inequality behind the major-arc energy bound. -/
theorem energyTriangleSquare (s p : ℝ) :
    15 * (s + p) ^ 2 ≤ 1945 * s ^ 2 +
      (1945 * 15 / (1945 - 15) : ℝ) * p ^ 2 := by
  nlinarith only [sq_nonneg (1930 * s - 15 * p)]

/-- A major-arc bound on S-P gives a pointwise bound for S²-P². -/
theorem majorResidualEnergyBound (S P : ℂ) {scale : ℝ} (hScale : 0 ≤ scale)
    (hMajor : ‖S - P‖ ^ 2 ≤ 15 * scale) :
    ‖S ^ 2 - P ^ 2‖ ^ 2 ≤ 1945 * scale * ‖S‖ ^ 2 +
      (1945 * 15 / (1945 - 15) : ℝ) * scale * ‖P‖ ^ 2 := by
  have hSum : ‖S + P‖ ^ 2 ≤ (‖S‖ + ‖P‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le S P) 2
  calc
    _ = ‖S - P‖ ^ 2 * ‖S + P‖ ^ 2 := by
      rw [show S ^ 2 - P ^ 2 = (S - P) * (S + P) by ring, norm_mul, mul_pow]
    _ ≤ (15 * scale) * (‖S‖ + ‖P‖) ^ 2 :=
      mul_le_mul hMajor hSum (sq_nonneg _) (by positivity)
    _ ≤ scale * (1945 * ‖S‖ ^ 2 +
        (1945 * 15 / (1945 - 15) : ℝ) * ‖P‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left (energyTriangleSquare ‖S‖ ‖P‖) hScale
      nlinarith only [h]
    _ = _ := by ring

/-- On a minor arc P vanishes, and the bound on S alone suffices. -/
theorem minorResidualEnergyBound (S P : ℂ) {scale : ℝ}
    (hP : P = 0) (hMinor : ‖S‖ ^ 2 ≤ 1945 * scale) :
    ‖S ^ 2 - P ^ 2‖ ^ 2 ≤ 1945 * scale * ‖S‖ ^ 2 +
      (1945 * 15 / (1945 - 15) : ℝ) * scale * ‖P‖ ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hMinor (sq_nonneg ‖S‖)
  simpa [hP, norm_pow, pow_two] using h

/-- Either of the paper's two arc estimates implies one common pointwise
energy bound. -/
theorem residualEnergyBoundOfArcCases (S P : ℂ) {scale : ℝ}
    (hScale : 0 ≤ scale)
    (hArc : ‖S - P‖ ^ 2 ≤ 15 * scale ∨
      (P = 0 ∧ ‖S‖ ^ 2 ≤ 1945 * scale)) :
    ‖S ^ 2 - P ^ 2‖ ^ 2 ≤ 1945 * scale * ‖S‖ ^ 2 +
      (1945 * 15 / (1945 - 15) : ℝ) * scale * ‖P‖ ^ 2 := by
  rcases hArc with hMajor | ⟨hP, hMinor⟩
  · exact majorResidualEnergyBound S P hScale hMajor
  · exact minorResidualEnergyBound S P hP hMinor

/-- Integrate the pointwise arc bounds.  L⁴ membership supplies every
integrability hypothesis used by the integral comparison. -/
theorem residualIntegralEnergyFromArcCases
    (S P : AddCircle (1 : ℝ) → ℂ)
    (hS : MemLp S 4 AddCircle.haarAddCircle)
    (hP : MemLp P 4 AddCircle.haarAddCircle)
    {scale : ℝ} (hScale : 0 ≤ scale)
    (hArc : ∀ᵐ t ∂AddCircle.haarAddCircle,
      ‖S t - P t‖ ^ 2 ≤ 15 * scale ∨
        (P t = 0 ∧ ‖S t‖ ^ 2 ≤ 1945 * scale)) :
    (∫ t : AddCircle (1 : ℝ), ‖S t ^ 2 - P t ^ 2‖ ^ 2
        ∂AddCircle.haarAddCircle) ≤
      1945 * scale * (∫ t : AddCircle (1 : ℝ), ‖S t‖ ^ 2
        ∂AddCircle.haarAddCircle) +
      (1945 * 15 / (1945 - 15) : ℝ) * scale *
        (∫ t : AddCircle (1 : ℝ), ‖P t‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  have hS2 : MemLp S 2 AddCircle.haarAddCircle := hS.mono_exponent (by norm_num)
  have hP2 : MemLp P 2 AddCircle.haarAddCircle := hP.mono_exponent (by norm_num)
  have hSInt := (memLp_two_iff_integrable_sq_norm hS2.aestronglyMeasurable).mp hS2
  have hPInt := (memLp_two_iff_integrable_sq_norm hP2.aestronglyMeasurable).mp hP2
  have hR := square_sub_square_memLp_two S P hS hP
  have hRInt := (memLp_two_iff_integrable_sq_norm hR.aestronglyMeasurable).mp hR
  have hBound := integral_mono_ae hRInt
    ((hSInt.const_mul (1945 * scale)).add
      (hPInt.const_mul ((1945 * 15 / (1945 - 15) : ℝ) * scale)))
    (hArc.mono fun t ht => residualEnergyBoundOfArcCases (S t) (P t) hScale ht)
  simpa only [Pi.add_apply,
    integral_add (hSInt.const_mul (1945 * scale))
      (hPInt.const_mul ((1945 * 15 / (1945 - 15) : ℝ) * scale)),
    integral_const_mul] using hBound

/-- The paper's scale and two separate L² budgets give its explicit residual
integral energy coefficient. -/
theorem residualIntegralEnergyAtScale
    (S P : AddCircle (1 : ℝ) → ℂ)
    (hS : MemLp S 4 AddCircle.haarAddCircle)
    (hP : MemLp P 4 AddCircle.haarAddCircle)
    {X : ℝ} (hX : 1 ≤ X)
    (hArc : ∀ᵐ t ∂AddCircle.haarAddCircle,
      ‖S t - P t‖ ^ 2 ≤ 15 * (X * Real.sqrt X * Real.log X ^ 2) ∨
        (P t = 0 ∧ ‖S t‖ ^ 2 ≤ 1945 * (X * Real.sqrt X * Real.log X ^ 2)))
    (hSEnergy : (∫ t : AddCircle (1 : ℝ), ‖S t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (89 / 40 : ℝ) * (X * Real.log X))
    (hPEnergy : (∫ t : AddCircle (1 : ℝ), ‖P t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (211 / 100 : ℝ) * (X * Real.log X)) :
    (∫ t : AddCircle (1 : ℝ), ‖S t ^ 2 - P t ^ 2‖ ^ 2
      ∂AddCircle.haarAddCircle) ≤
      (16827751 / 3860 : ℝ) * (Real.sqrt X * Real.log X ^ 3) * X ^ 2 := by
  have hXNonneg : 0 ≤ X := by linarith
  have hScale : 0 ≤ X * Real.sqrt X * Real.log X ^ 2 := by positivity
  have hIntegral := residualIntegralEnergyFromArcCases S P hS hP hScale hArc
  have hFirst := mul_le_mul_of_nonneg_left hSEnergy
    (show 0 ≤ 1945 * (X * Real.sqrt X * Real.log X ^ 2) by positivity)
  have hSecond := mul_le_mul_of_nonneg_left hPEnergy
    (show 0 ≤ (1945 * 15 / (1945 - 15) : ℝ) *
      (X * Real.sqrt X * Real.log X ^ 2) by positivity)
  calc
    _ ≤ 1945 * (X * Real.sqrt X * Real.log X ^ 2) *
        ((89 / 40 : ℝ) * (X * Real.log X)) +
        (1945 * 15 / (1945 - 15) : ℝ) * (X * Real.sqrt X * Real.log X ^ 2) *
          ((211 / 100 : ℝ) * (X * Real.log X)) := by
      linarith only [hIntegral, hFirst, hSecond]
    _ = _ := by ring

end GoldbachAudit.PaperA
