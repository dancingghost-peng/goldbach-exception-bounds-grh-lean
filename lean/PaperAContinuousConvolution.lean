import PaperAContinuousTail

/-!
Fourier inversion of I_X squared gives the genuine convolution J_X(N).
All transforms are pointwise integrals.  This supplies the full real-axis
main term before the rational arcs are truncated and summed.
-/

noncomputable section

open MeasureTheory Set
open scoped FourierTransform

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperContinuousTerm_square_fourier_eq_mainTerm {X : ℝ} (hX : 0 < X) (N : ℝ) :
    (∫ beta : ℝ, paperContinuousTerm X beta ^ 2 * paperPhase (-N) beta) =
      (paperMainTerm X N : ℂ) := by
  let f : ℝ → ℂ := scaledPaperWeight X
  let g : ℝ → ℂ := fun beta => paperPhase (-N) beta * 𝓕⁻ f beta
  have hf : Integrable f := scaledPaperWeight_integrable hX
  have hI : Integrable (𝓕⁻ f) := continuousPaperKernel_integrable hX
  have hF : Integrable (𝓕 f) := scaledPaperWeight_fourier_integrable hX
  have hPhaseCont : Continuous (paperPhase (-N)) := by
    exact paperPhase_continuous.comp (continuous_const.prodMk continuous_id)
  have hg : Integrable g := by
    exact hI.bdd_mul hPhaseCont.aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall (fun beta => (paperPhase_norm (-N) beta).le))
  have hInv : 𝓕 (𝓕⁻ f) = f := (scaledPaperWeight_continuous X).fourier_fourierInv_eq hf hF
  have hGInv (v : ℝ) : 𝓕⁻ g v = f (N - v) := by
    calc
      _ = 𝓕 (𝓕⁻ f) (N - v) := by
        rw [Real.fourierInv_eq', Real.fourier_eq']
        apply integral_congr_ae
        filter_upwards with beta
        simp only [g, paperPhase, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      _ = _ := congrFun hInv (N - v)
  have hFlip : (-(innerₗ ℝ)).flip = -(innerₗ ℝ) := by
    ext
    simp only [LinearMap.flip_apply, LinearMap.neg_apply]
  have hSwap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := -(innerₗ ℝ))
    Real.continuous_fourierChar continuous_inner.neg hf hg
  rw [hFlip] at hSwap
  change (∫ beta : ℝ, 𝓕⁻ f beta * g beta) = ∫ v : ℝ, f v * 𝓕⁻ g v at hSwap
  simp_rw [hGInv] at hSwap
  calc
    _ = ∫ beta : ℝ, 𝓕⁻ f beta * g beta := by
      apply integral_congr_ae
      filter_upwards with beta
      rw [paperContinuousTerm_eq_kernel hX beta]
      change (𝓕⁻ f beta) ^ 2 * paperPhase (-N) beta = 𝓕⁻ f beta * g beta
      dsimp [g]
      ring
    _ = ∫ v : ℝ, f v * f (N - v) := hSwap
    _ = (paperMainTerm X N : ℂ) := by
      change (∫ v : ℝ, (paperWeight (v / X) : ℂ) *
        (paperWeight ((N - v) / X) : ℂ)) = _
      simp only [← Complex.ofReal_mul]
      exact integral_complex_ofReal

theorem paperContinuousTerm_square_fourier_value {X N : ℝ}
    (hX : 0 < X) (hNX : X ≤ N) (hN2X : N ≤ 2 * X) :
    (∫ beta : ℝ, paperContinuousTerm X beta ^ 2 * paperPhase (-N) beta) =
      ((N - X / 4 : ℝ) : ℂ) := by
  rw [paperContinuousTerm_square_fourier_eq_mainTerm hX N, paperMainTerm_value hX hNX hN2X]

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperContinuousTerm_square_fourier_eq_mainTerm
#print axioms GoldbachAudit.PaperA.paperContinuousTerm_square_fourier_eq_mainTerm
#check GoldbachAudit.PaperA.paperContinuousTerm_square_fourier_value
#print axioms GoldbachAudit.PaperA.paperContinuousTerm_square_fourier_value
