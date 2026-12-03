import GoldbachAudit.PaperAMajorModel
import PaperAPhaseDecay
import PaperARealPlancherel

/-!
The actual integral I_X(beta), its quadratic Fourier decay and real-line
energy, with Paper A's original piecewise linear weight and phase.
-/

noncomputable section

open MeasureTheory Set
open scoped FourierTransform

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperContinuousTerm_quadratic_decay {X beta : ℝ}
    (hX : 0 < X) (hBeta : beta ≠ 0) :
    ‖paperContinuousTerm X beta‖ ≤
      10 / (4 * Real.pi ^ 2 * X * beta ^ 2) := by
  let c : ℂ := ((2 * Real.pi * beta * X : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hBeta) hX.ne'))
      Complex.I_ne_zero
  have hRe : c.re = 0 := by simp [c]
  have hPhase (u : ℝ) : paperPhase beta (X * u) = Complex.exp (c * (u : ℂ)) := by
    unfold paperPhase
    congr 1
    dsimp [c]
    push_cast
    ring
  have hNorm : ‖c‖ ^ 2 = 4 * Real.pi ^ 2 * beta ^ 2 * X ^ 2 := by
    dsimp [c]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    simp only [mul_pow, sq_abs]
    ring
  have hDecay := norm_paperWeight_cexp_integral_le hc hRe
  unfold paperContinuousTerm
  simp_rw [hPhase]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
  calc
    _ ≤ X * (10 / ‖c‖ ^ 2) := mul_le_mul_of_nonneg_left hDecay hX.le
    _ = 10 / (4 * Real.pi ^ 2 * X * beta ^ 2) := by
      rw [hNorm]
      field_simp
      <;> ring

theorem paperContinuousTerm_integrable {X : ℝ} (hX : 0 < X) :
    Integrable (paperContinuousTerm X) := by
  apply integrable_of_bounded_quadratic_decay (paperContinuousTerm_continuous X)
    (A := 3 * X) (C := 10 / (4 * Real.pi ^ 2 * X)) (by positivity) (by positivity)
  · intro beta
    simpa only [abs_of_pos hX] using paperContinuousTerm_norm X beta
  · intro beta hBeta
    simpa only [div_div] using paperContinuousTerm_quadratic_decay hX hBeta

theorem continuousPaperKernel_integrable {X : ℝ} (hX : 0 < X) :
    Integrable (continuousPaperKernel X) := by
  apply (paperContinuousTerm_integrable hX).congr
  filter_upwards with beta
  exact paperContinuousTerm_eq_kernel hX beta

theorem scaledPaperWeight_fourier_integrable {X : ℝ} (hX : 0 < X) :
    Integrable (𝓕 (scaledPaperWeight X)) := by
  have hI := continuousPaperKernel_integrable hX
  change Integrable (𝓕⁻ (scaledPaperWeight X)) at hI
  have hReflection : 𝓕⁻ (scaledPaperWeight X) =
      fun beta : ℝ => 𝓕 (scaledPaperWeight X) (-beta) :=
    funext (Real.fourierInv_eq_fourier_neg _)
  rw [hReflection] at hI
  simpa only [neg_neg] using hI.comp_neg

/-- The exact continuous Plancherel identity used in the paper's model budget. -/
theorem paperContinuousTerm_square_integral {X : ℝ} (hX : 0 < X) :
    (∫ beta : ℝ, ‖paperContinuousTerm X beta‖ ^ 2) = 13 * X / 6 := by
  calc
    _ = ∫ beta : ℝ, ‖𝓕 (scaledPaperWeight X) (-beta)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards with beta
      rw [paperContinuousTerm_eq_kernel hX beta]
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (Real.fourierInv_eq_fourier_neg _ beta)
    _ = ∫ beta : ℝ, ‖𝓕 (scaledPaperWeight X) beta‖ ^ 2 :=
      integral_neg_eq_self (fun beta : ℝ => ‖𝓕 (scaledPaperWeight X) beta‖ ^ 2) volume
    _ = ∫ v : ℝ, ‖scaledPaperWeight X v‖ ^ 2 :=
      integral_norm_fourier_sq_of_integrable (scaledPaperWeight_continuous X)
        (scaledPaperWeight_integrable hX) (scaledPaperWeight_fourier_integrable hX)
    _ = 13 * X / 6 := scaledPaperWeight_square_integral hX

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperContinuousTerm_quadratic_decay
#print axioms GoldbachAudit.PaperA.paperContinuousTerm_quadratic_decay
#check GoldbachAudit.PaperA.paperContinuousTerm_square_integral
#print axioms GoldbachAudit.PaperA.paperContinuousTerm_square_integral
