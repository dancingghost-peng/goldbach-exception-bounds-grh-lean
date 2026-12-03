import PaperAContinuousEnergy

/-!
The real-axis tails of the paper's genuine continuous Fourier integral.
The cut is a strict inequality; its endpoints have Lebesgue measure zero.
-/

noncomputable section

open MeasureTheory Set

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem integral_Ioi_inv_fourth {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ in Ioi r, (t ^ 4)⁻¹) = 1 / (3 * r ^ 3) := by
  have hRpow (t : ℝ) : t ^ (-4 : ℝ) = (t ^ 4)⁻¹ := by
    rw [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat]
  have h := integral_Ioi_rpow_of_lt (a := (-4 : ℝ)) (by norm_num) hr
  simp only [hRpow] at h
  rw [h]
  norm_num
  ring

theorem integrableOn_Ioi_inv_fourth {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => (t ^ 4)⁻¹) (Ioi r) := by
  simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat] using
    integrableOn_Ioi_rpow_of_lt (a := (-4 : ℝ)) (by norm_num) hr

theorem quadratic_decay_positive_tail {f : ℝ → ℂ}
    (hSquare : Integrable (fun t : ℝ => ‖f t‖ ^ 2)) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r)
    (hDecay : ∀ t, 0 < t → ‖f t‖ ≤ C / t ^ 2) :
    (∫ t : ℝ in Ioi r, ‖f t‖ ^ 2) ≤ C ^ 2 / (3 * r ^ 3) := by
  have hDom : IntegrableOn (fun t : ℝ => C ^ 2 * (t ^ 4)⁻¹) (Ioi r) :=
    (integrableOn_Ioi_inv_fourth hr).const_mul (C ^ 2)
  calc
    _ ≤ ∫ t : ℝ in Ioi r, C ^ 2 * (t ^ 4)⁻¹ := by
      apply integral_mono_ae hSquare.integrableOn hDom
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hr.trans ht
      calc
        _ ≤ (C / t ^ 2) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hDecay t ht0)
        _ = _ := by rw [div_pow]; ring
    _ = C ^ 2 / (3 * r ^ 3) := by
      rw [integral_const_mul, integral_Ioi_inv_fourth hr]
      ring

theorem paperContinuousTerm_norm_square_integrable {X : ℝ} (hX : 0 < X) :
    Integrable (fun beta : ℝ => ‖paperContinuousTerm X beta‖ ^ 2) := by
  have h := (paperContinuousTerm_integrable hX).norm.mul_bdd
    (paperContinuousTerm_continuous X).norm.aestronglyMeasurable
    (c := 3 * X) (Filter.Eventually.of_forall (fun beta => by
      simpa only [norm_norm, abs_of_pos hX] using paperContinuousTerm_norm X beta))
  simpa only [pow_two] using h

/-- Each half of the real-axis tail has the coefficient 25/(12*pi^4). -/
theorem paperContinuousTerm_positive_tail {X r : ℝ} (hX : 0 < X) (hr : 0 < r) :
    (∫ beta : ℝ in Ioi r, ‖paperContinuousTerm X beta‖ ^ 2) ≤
      25 / (12 * Real.pi ^ 4 * X ^ 2 * r ^ 3) := by
  have h := quadratic_decay_positive_tail
    (paperContinuousTerm_norm_square_integrable hX)
    (C := 10 / (4 * Real.pi ^ 2 * X)) (by positivity) hr (by
      intro beta hBeta
      simpa only [div_div] using paperContinuousTerm_quadratic_decay hX hBeta.ne')
  convert h using 1
  field_simp
  <;> ring

/-- Both actual tails together have the paper's coefficient 25/(6*pi^4). -/
theorem paperContinuousTerm_two_tails {X r : ℝ} (hX : 0 < X) (hr : 0 < r) :
    (∫ beta : ℝ in Iio (-r), ‖paperContinuousTerm X beta‖ ^ 2) +
      (∫ beta : ℝ in Ioi r, ‖paperContinuousTerm X beta‖ ^ 2) ≤
      25 / (6 * Real.pi ^ 4 * X ^ 2 * r ^ 3) := by
  have hNeg : (∫ beta : ℝ in Iio (-r), ‖paperContinuousTerm X beta‖ ^ 2) =
      ∫ beta : ℝ in Ioi r, ‖paperContinuousTerm X (-beta)‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
    rw [← integral_neg_eq_self
      ((Iio (-r)).indicator (fun beta : ℝ => ‖paperContinuousTerm X beta‖ ^ 2)) volume]
    apply integral_congr_ae
    filter_upwards with beta
    simp only [indicator_apply, mem_Iio, mem_Ioi, neg_lt_neg_iff]
  rw [hNeg]
  have hLeft := quadratic_decay_positive_tail
    ((paperContinuousTerm_norm_square_integrable hX).comp_neg)
    (C := 10 / (4 * Real.pi ^ 2 * X)) (by positivity) hr (by
      intro beta hBeta
      have h := paperContinuousTerm_quadratic_decay hX (neg_ne_zero.mpr hBeta.ne')
      simpa only [neg_sq, div_div] using h)
  have hRight := paperContinuousTerm_positive_tail hX hr
  have hConvert : (10 / (4 * Real.pi ^ 2 * X)) ^ 2 / (3 * r ^ 3) =
      25 / (12 * Real.pi ^ 4 * X ^ 2 * r ^ 3) := by field_simp; ring
  rw [hConvert] at hLeft
  calc
    _ ≤ 25 / (12 * Real.pi ^ 4 * X ^ 2 * r ^ 3) +
          25 / (12 * Real.pi ^ 4 * X ^ 2 * r ^ 3) := add_le_add hLeft hRight
    _ = _ := by ring

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperContinuousTerm_two_tails
#print axioms GoldbachAudit.PaperA.paperContinuousTerm_two_tails
