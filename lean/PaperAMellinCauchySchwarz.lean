import PaperAWeightedPlancherel
import PaperAMellinCauchyWeight

/-! The weighted Mellin estimate from genuine L1/L2 functions and Plancherel. -/

noncomputable section
open MeasureTheory
open scoped FourierTransform
set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem integral_mul_le_sqrt_integral_sq {a b : ℝ → ℝ}
    (ha : MemLp a 2) (hb : MemLp b 2)
    (haNonneg : ∀ t, 0 ≤ a t) (hbNonneg : ∀ t, 0 ≤ b t) :
    (∫ t : ℝ, a t * b t) ≤
      Real.sqrt (∫ t : ℝ, a t ^ 2) * Real.sqrt (∫ t : ℝ, b t ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) (by exact Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (Filter.Eventually.of_forall haNonneg) (Filter.Eventually.of_forall hbNonneg)
    (by simpa using ha) (by simpa using hb)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

theorem mellinFourierTrace_continuous {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (mellinFourierTrace f) := by
  have hFourier : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  exact hFourier.comp (continuous_id.div_const _)

theorem mellinFourierTrace_cauchy {q : ℕ} [NeZero q] {f h : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (hf : Integrable f) (hfTwo : MemLp f 2)
    (hh : Integrable h) (hhTwo : MemLp h 2)
    (hDeriv : ∀ ξ : ℝ, 𝓕 h ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * 𝓕 f ξ) :
    Integrable (fun t : ℝ => PaperADirichletFoundation.paperUq q t * ‖mellinFourierTrace f t‖) ∧
      (∫ t : ℝ, PaperADirichletFoundation.paperUq q t * ‖mellinFourierTrace f t‖) ≤
        (21 / 10 : ℝ) * mellinLogBudget q T * Real.sqrt (2 * Real.pi * T) *
          Real.sqrt ((∫ v : ℝ, ‖f v‖ ^ 2) + T⁻¹ ^ 2 * (∫ v : ℝ, ‖h v‖ ^ 2)) := by
  let a : ℝ → ℝ := fun t => PaperADirichletFoundation.paperUq q t /
    Real.sqrt (1 + (t / T) ^ 2)
  let b : ℝ → ℝ := fun t => Real.sqrt (1 + (t / T) ^ 2) * ‖mellinFourierTrace f t‖
  have hDen (t : ℝ) : 0 < 1 + (t / T) ^ 2 := by positivity
  have haSq (t : ℝ) : a t ^ 2 =
      PaperADirichletFoundation.paperUq q t ^ 2 / (1 + (t / T) ^ 2) := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (hDen t).le]
  have hbSq (t : ℝ) : b t ^ 2 =
      (1 + (t / T) ^ 2) * ‖mellinFourierTrace f t‖ ^ 2 := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (hDen t).le]
  have hU : Continuous (PaperADirichletFoundation.paperUq q) := by
    unfold PaperADirichletFoundation.paperUq
    have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
    exact continuous_const.add ((continuous_const.mul (continuous_const.add continuous_abs)).log
      (fun t => ne_of_gt (mul_pos hq (by change 0 < 4 + |t|; linarith [abs_nonneg t]))))
  have haCont : Continuous a :=
    hU.div (by fun_prop) (fun t => ne_of_gt (Real.sqrt_pos.2 (hDen t)))
  have hbCont : Continuous b := by
    apply Continuous.mul
    · fun_prop
    · exact (mellinFourierTrace_continuous hf).norm
  have haTwo : MemLp a 2 := (memLp_two_iff_integrable_sq haCont.aestronglyMeasurable).2 (by
    simp_rw [haSq]
    exact mellinCauchyWeight_integrable hT)
  have hbTwo : MemLp b 2 := (memLp_two_iff_integrable_sq hbCont.aestronglyMeasurable).2 (by
    simp_rw [hbSq]
    exact mellinFourierTrace_weighted_integrable hT.ne' hf hfTwo hh hhTwo hDeriv)
  have haNonneg (t : ℝ) : 0 ≤ a t := by
    apply div_nonneg
    · linarith [PaperADirichletFoundation.paperUq_ge_ten q t]
    · exact Real.sqrt_nonneg _
  have hbNonneg (t : ℝ) : 0 ≤ b t := by dsimp [b]; positivity
  have hProduct (t : ℝ) : a t * b t =
      PaperADirichletFoundation.paperUq q t * ‖mellinFourierTrace f t‖ := by
    dsimp [a, b]
    field_simp [ne_of_gt (Real.sqrt_pos.2 (hDen t))]
  have hIntegrable : Integrable (fun t : ℝ =>
      PaperADirichletFoundation.paperUq q t * ‖mellinFourierTrace f t‖) := by
    have hi : Integrable (fun t : ℝ => a t * b t) := haTwo.integrable_mul hbTwo
    simpa only [hProduct] using hi
  refine ⟨hIntegrable, ?_⟩
  have hCS := integral_mul_le_sqrt_integral_sq haTwo hbTwo haNonneg hbNonneg
  simp_rw [hProduct, haSq, hbSq] at hCS
  rw [mellinFourierTrace_weighted_integral hT.ne' hf hfTwo hh hhTwo hDeriv] at hCS
  have hFirst := Real.sqrt_le_sqrt (mellinCauchyWeight_integral_le (q := q) hT)
  have hLog : 0 ≤ mellinLogBudget q T := by linarith [mellinLogBudget_ge_ten (q := q) hT]
  have hRoot : Real.sqrt ((441 / 100 : ℝ) * T * mellinLogBudget q T ^ 2) =
      (21 / 10 : ℝ) * mellinLogBudget q T * Real.sqrt T := by
    rw [show (441 / 100 : ℝ) * T * mellinLogBudget q T ^ 2 =
      ((21 / 10 : ℝ) * mellinLogBudget q T) ^ 2 * T by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hRoot] at hFirst
  calc
    _ ≤ _ := hCS
    _ ≤ ((21 / 10 : ℝ) * mellinLogBudget q T * Real.sqrt T) *
        Real.sqrt (2 * Real.pi * ((∫ v : ℝ, ‖f v‖ ^ 2) +
          T⁻¹ ^ 2 * (∫ v : ℝ, ‖h v‖ ^ 2))) :=
      mul_le_mul_of_nonneg_right hFirst (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
        Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
      ring

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.mellinFourierTrace_cauchy
#print axioms GoldbachAudit.PaperA.mellinFourierTrace_cauchy
