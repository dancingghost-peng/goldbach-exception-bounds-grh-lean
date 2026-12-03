import GoldbachAudit.PaperAGrh
import Mathlib.Analysis.Fourier.AddCircle

/-!
The Fourier-energy part of Paper A. The residual is the real part of the
actual Fourier coefficient of an L² function on the unit circle. Parseval
proves its square summability and transfers an integral energy bound to the
counting theorem. The amplitude and integral estimates remain explicit inputs.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

/-- The unit circle uses Haar measure of total mass one. -/
abbrev CircleL2 := Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))

/-- Real Fourier residual, with the usual negative-frequency convention. -/
def fourierResidual (f : CircleL2) (n : ℤ) : ℝ :=
  (fourierCoeff f n).re

theorem re_sq_le_norm_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  have h := Complex.sq_norm_sub_sq_re z
  nlinarith only [h, sq_nonneg z.im]

/-- The complex Fourier coefficients are square summable by their Hilbert-basis
representation. -/
theorem summable_fourier_norm_sq (f : CircleL2) :
    Summable fun n : ℤ => ‖fourierCoeff f n‖ ^ 2 := by
  have h := (lp.memℓp (fourierBasis.repr f)).summable (by norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
    fourierBasis_repr] using h

/-- Square summability of the actual real Fourier residual. -/
theorem summable_fourierResidual_sq (f : CircleL2) :
    Summable fun n : ℤ => fourierResidual f n ^ 2 := by
  exact Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => re_sq_le_norm_sq _) (summable_fourier_norm_sq f)

/-- Parseval bounds the real Fourier energy by the integral of the squared norm. -/
theorem fourierResidual_energy_le (f : CircleL2) :
    ∑' n : ℤ, fourierResidual f n ^ 2 ≤
      ∫ t : AddCircle (1 : ℝ), ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  calc
    _ ≤ ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 :=
      Summable.tsum_le_tsum (fun n => re_sq_le_norm_sq _)
        (summable_fourierResidual_sq f) (summable_fourier_norm_sq f)
    _ = _ := tsum_sq_fourierCoeff f

/-- If the Fourier coefficients are real, the real residual has exactly the
full Parseval energy. -/
theorem fourierResidual_energy_eq (f : CircleL2)
    (hReal : ∀ n : ℤ, (fourierCoeff f n).im = 0) :
    ∑' n : ℤ, fourierResidual f n ^ 2 =
      ∫ t : AddCircle (1 : ℝ), ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  calc
    _ = ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 := by
      apply tsum_congr
      intro n
      have h := Complex.sq_norm_sub_sq_re (fourierCoeff f n)
      simp only [hReal n, zero_pow (by decide : 2 ≠ 0)] at h
      dsimp [fourierResidual]
      linarith only [h]
    _ = _ := tsum_sq_fourierCoeff f

/-- Passing a square-integrable function to `Lp` preserves its Fourier
coefficients. This connects the energy argument to a specified residual
function before quotienting by almost-everywhere equality. -/
theorem fourierCoeff_memLp_toLp (f : AddCircle (1 : ℝ) → ℂ)
    (hf : MemLp f 2 AddCircle.haarAddCircle) (n : ℤ) :
    fourierCoeff (hf.toLp f) n = fourierCoeff f n := by
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

/-- Square summability for a specified square-integrable residual function. -/
theorem summable_re_fourierCoeff_sq (f : AddCircle (1 : ℝ) → ℂ)
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    Summable fun n : ℤ => (fourierCoeff f n).re ^ 2 := by
  simpa only [fourierResidual, fourierCoeff_memLp_toLp] using
    summable_fourierResidual_sq (hf.toLp f)

/-- Parseval's bound stated on an actual function, without an `Lp` quotient
in either the coefficients or the integral. -/
theorem re_fourierCoeff_energy_le (f : AddCircle (1 : ℝ) → ℂ)
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    ∑' n : ℤ, (fourierCoeff f n).re ^ 2 ≤
      ∫ t : AddCircle (1 : ℝ), ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  have h := fourierResidual_energy_le (hf.toLp f)
  simp only [fourierResidual, fourierCoeff_memLp_toLp] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

/-- Hölder sends the square of an L⁴ function to L². -/
theorem square_memLp_two_of_four (S : AddCircle (1 : ℝ) → ℂ)
    (hS : MemLp S 4 AddCircle.haarAddCircle) :
    MemLp (fun t => S t ^ 2) 2 AddCircle.haarAddCircle := by
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  simpa only [pow_two] using (hS.fun_mul hS :
    MemLp (fun t => S t * S t) 2 AddCircle.haarAddCircle)

/-- The actual residual function S² − P² is L² when the two factors are L⁴. -/
theorem square_sub_square_memLp_two (S P : AddCircle (1 : ℝ) → ℂ)
    (hS : MemLp S 4 AddCircle.haarAddCircle)
    (hP : MemLp P 4 AddCircle.haarAddCircle) :
    MemLp (fun t => S t ^ 2 - P t ^ 2) 2 AddCircle.haarAddCircle :=
  (square_memLp_two_of_four S hS).sub (square_memLp_two_of_four P hP)

/-- Strong measurability and separate bounds on S and P suffice for the
paper's actual S² − P² residual to be L². -/
theorem square_sub_square_memLp_two_of_bound
    (S P : AddCircle (1 : ℝ) → ℂ)
    (hS : AEStronglyMeasurable S AddCircle.haarAddCircle)
    (hP : AEStronglyMeasurable P AddCircle.haarAddCircle)
    (sBound pBound : ℝ)
    (hSBound : ∀ᵐ t ∂AddCircle.haarAddCircle, ‖S t‖ ≤ sBound)
    (hPBound : ∀ᵐ t ∂AddCircle.haarAddCircle, ‖P t‖ ≤ pBound) :
    MemLp (fun t => S t ^ 2 - P t ^ 2) 2 AddCircle.haarAddCircle :=
  square_sub_square_memLp_two S P
    (MemLp.of_bound hS sBound hSBound) (MemLp.of_bound hP pBound hPBound)

/-- Fourier square summability for the paper's actual difference of squares. -/
theorem square_sub_square_fourier_summable (S P : AddCircle (1 : ℝ) → ℂ)
    (hS : MemLp S 4 AddCircle.haarAddCircle)
    (hP : MemLp P 4 AddCircle.haarAddCircle) :
    Summable fun n : ℤ => (fourierCoeff (fun t => S t ^ 2 - P t ^ 2) n).re ^ 2 :=
  summable_re_fourierCoeff_sq _ (square_sub_square_memLp_two S P hS hP)

/-- Multiplication by a Fourier monomial preserves integrability. -/
theorem integrable_fourier_mul (f : AddCircle (1 : ℝ) → ℂ)
    (hf : Integrable f AddCircle.haarAddCircle) (n : ℤ) :
    Integrable (fun t => fourier (-n) t * f t) AddCircle.haarAddCircle := by
  apply hf.bdd_mul (c := 1) (fourier (-n)).continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun _t => (Circle.norm_coe _).le)

/-- Fourier coefficients preserve subtraction for integrable functions. -/
theorem fourierCoeff_sub_of_integrable (f g : AddCircle (1 : ℝ) → ℂ)
    (hf : Integrable f AddCircle.haarAddCircle)
    (hg : Integrable g AddCircle.haarAddCircle) (n : ℤ) :
    fourierCoeff (fun t => f t - g t) n = fourierCoeff f n - fourierCoeff g n := by
  simp only [fourierCoeff, smul_eq_mul, mul_sub]
  exact integral_sub (integrable_fourier_mul f hf n) (integrable_fourier_mul g hg n)

/-- The paper's Fourier residual is the difference of the two individual
square coefficients, with integrability derived from S,P ∈ L⁴. -/
theorem fourierCoeff_square_sub_square (S P : AddCircle (1 : ℝ) → ℂ)
    (hS : MemLp S 4 AddCircle.haarAddCircle)
    (hP : MemLp P 4 AddCircle.haarAddCircle) (n : ℤ) :
    fourierCoeff (fun t => S t ^ 2 - P t ^ 2) n =
      fourierCoeff (fun t => S t ^ 2) n - fourierCoeff (fun t => P t ^ 2) n :=
  fourierCoeff_sub_of_integrable _ _
    ((square_memLp_two_of_four S hS).integrable (by norm_num))
    ((square_memLp_two_of_four P hP).integrable (by norm_num)) n

theorem re_fourierCoeff_square_sub_square (S P : AddCircle (1 : ℝ) → ℂ)
    (hS : MemLp S 4 AddCircle.haarAddCircle)
    (hP : MemLp P 4 AddCircle.haarAddCircle) (n : ℤ) :
    (fourierCoeff (fun t => S t ^ 2 - P t ^ 2) n).re =
      (fourierCoeff (fun t => S t ^ 2) n).re -
        (fourierCoeff (fun t => P t ^ 2) n).re := by
  rw [fourierCoeff_square_sub_square S P hS hP n, Complex.sub_re]

/-- Assemble the paper's Fourier bounds once amplitude and integral estimates
have been proved for the same L² function. Summability is discharged here. -/
theorem dyadicFourierBounds_of_integral {X : ℝ} (f : CircleL2)
    (hAmp : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ¬ GoldbachAudit.Reduction.Represents n →
      (974913 / 1000000 : ℝ) * X ≤ -fourierResidual f n)
    (hIntegral :
      (∫ t : AddCircle (1 : ℝ), ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        (16827751 / 3860 : ℝ) * (Real.sqrt X * Real.log X ^ 3) * X ^ 2) :
    DyadicFourierBounds X (fourierResidual f) where
  amplitude := hAmp
  summable := summable_fourierResidual_sq f
  energy := (fourierResidual_energy_le f).trans hIntegral

/-- Count the true Goldbach exceptions from amplitude and integral estimates
on a single Fourier residual. -/
theorem dyadicCountFromFourierIntegral {X : ℝ} (hX : 0 < X) (f : CircleL2)
    (hAmp : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ¬ GoldbachAudit.Reduction.Represents n →
      (974913 / 1000000 : ℝ) * X ≤ -fourierResidual f n)
    (hIntegral :
      (∫ t : AddCircle (1 : ℝ), ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        (16827751 / 3860 : ℝ) * (Real.sqrt X * Real.log X ^ 3) * X ^ 2) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ := by
  have bounds := dyadicFourierBounds_of_integral f hAmp hIntegral
  exact dyadicCountFromFourierBounds hX (fourierResidual f)
    bounds.amplitude bounds.summable bounds.energy

end GoldbachAudit.PaperA
