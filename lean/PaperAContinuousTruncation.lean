import PaperAContinuousConvolution

/-!
The actual error when I_X(beta)^2 e(-N beta) is truncated to one real arc.
The remaining arithmetic sum over rational arc centers is a separate step.
-/

noncomputable section

open MeasureTheory Set

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperContinuousTerm_square_phase_integrable {X : ℝ} (hX : 0 < X) (N : ℝ) :
    Integrable (fun beta : ℝ => paperContinuousTerm X beta ^ 2 * paperPhase (-N) beta) := by
  apply (integrable_norm_iff (by
    apply Continuous.aestronglyMeasurable
    exact ((paperContinuousTerm_continuous X).pow 2).mul
      (paperPhase_continuous.comp (continuous_const.prodMk continuous_id)))).mp
  simpa only [norm_mul, norm_pow, paperPhase_norm, mul_one] using
    paperContinuousTerm_norm_square_integrable hX

theorem paperContinuousTerm_truncation_error {X r : ℝ}
    (hX : 0 < X) (hr : 0 < r) (N : ℝ) :
    ‖(∫ beta in (-r)..r, paperContinuousTerm X beta ^ 2 * paperPhase (-N) beta) -
        (paperMainTerm X N : ℂ)‖ ≤
      25 / (6 * Real.pi ^ 4 * X ^ 2 * r ^ 3) := by
  let f : ℝ → ℂ := fun beta => paperContinuousTerm X beta ^ 2 * paperPhase (-N) beta
  have hf : Integrable f := paperContinuousTerm_square_phase_integrable hX N
  have hComplement : (Icc (-r) r)ᶜ = Iio (-r) ∪ Ioi r := by
    ext beta
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hDisjoint : Disjoint (Iio (-r)) (Ioi r) := by
    apply disjoint_left.mpr
    intro beta hLeft hRight
    change beta < -r at hLeft
    change r < beta at hRight
    linarith
  have hSplit : (∫ beta in (-r)..r, f beta) - (∫ beta : ℝ, f beta) =
      -(∫ beta in (Icc (-r) r)ᶜ, f beta) := by
    rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← integral_Icc_eq_integral_Ioc]
    have h := integral_add_compl (s := Icc (-r) r) measurableSet_Icc hf
    rw [← h]
    abel
  have hNorm (beta : ℝ) : ‖f beta‖ = ‖paperContinuousTerm X beta‖ ^ 2 := by
    simp only [f, norm_mul, norm_pow, paperPhase_norm, mul_one]
  change ‖(∫ beta in (-r)..r, f beta) - (paperMainTerm X N : ℂ)‖ ≤ _
  rw [← paperContinuousTerm_square_fourier_eq_mainTerm hX N]
  change ‖(∫ beta in (-r)..r, f beta) - (∫ beta : ℝ, f beta)‖ ≤ _
  rw [hSplit, norm_neg]
  calc
    _ ≤ ∫ beta in (Icc (-r) r)ᶜ, ‖f beta‖ := norm_integral_le_integral_norm _
    _ = (∫ beta in Iio (-r), ‖paperContinuousTerm X beta‖ ^ 2) +
          (∫ beta in Ioi r, ‖paperContinuousTerm X beta‖ ^ 2) := by
      simp_rw [hNorm]
      rw [hComplement]
      exact setIntegral_union hDisjoint measurableSet_Ioi
        (paperContinuousTerm_norm_square_integrable hX).integrableOn
        (paperContinuousTerm_norm_square_integrable hX).integrableOn
    _ ≤ _ := paperContinuousTerm_two_tails hX hr

/-- Substitute the original arc radius, with no unspecified tail cost. -/
theorem paperContinuousTerm_original_arc_error {X : ℝ} (hX : 4 ≤ X)
    {h : ℕ} (hh : 0 < h) (N : ℝ) :
    ‖(∫ beta in (-(paperArcRadius X h))..(paperArcRadius X h),
          paperContinuousTerm X beta ^ 2 * paperPhase (-N) beta) -
        (paperMainTerm X N : ℂ)‖ ≤
      25 * (100 * (h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ)) ^ 3 /
        (6 * Real.pi ^ 4 * X ^ 2) := by
  have hX0 : 0 < X := by linarith
  have hQ : (0 : ℝ) < (⌊Real.sqrt X⌋₊ : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Nat.floor_pos.mpr
    apply (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ X)).2
    norm_num
    linarith
  have hhR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hRadius : 0 < paperArcRadius X h := by unfold paperArcRadius; positivity
  have hBudget := paperContinuousTerm_truncation_error hX0 hRadius N
  convert hBudget using 1
  unfold paperArcRadius
  field_simp
  <;> ring

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperContinuousTerm_truncation_error
#print axioms GoldbachAudit.PaperA.paperContinuousTerm_truncation_error
