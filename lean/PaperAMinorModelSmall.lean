import PaperAMinorModelBudget
import PaperAArcFourier

/-! Small-denominator minor model terms, using the proved quadratic decay. -/

noncomputable section

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperFiveTwelfths_ge_hundred_thousand {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) : (100000 : ℝ) ≤ X ^ (5 / 12 : ℝ) := by
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30)
    (paperTwelfthRoot_ge_thirty hX) 5
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ X)] at hpow
  norm_num at hpow
  linarith

theorem paperMinorModel_small_scalar_budget {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    10000 * X ^ (1 / 3 : ℝ) * (1 + Real.log X / 3) ≤
      (1 / 10 : ℝ) * X ^ (3 / 4 : ℝ) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hlog := paperScale_log_ge_42 hX
  have hRootMul := mul_le_mul_of_nonneg_right (paperFiveTwelfths_ge_hundred_thousand hX)
    (by linarith : 0 ≤ Real.log X)
  have hscalar : 10000 * (1 + Real.log X / 3) ≤
      (1 / 10 : ℝ) * X ^ (5 / 12 : ℝ) * Real.log X := by
    nlinarith only [hRootMul, hlog]
  have hprod : X ^ (1 / 3 : ℝ) * X ^ (5 / 12 : ℝ) = X ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hX0]
    norm_num
  calc
    _ = X ^ (1 / 3 : ℝ) * (10000 * (1 + Real.log X / 3)) := by ring
    _ ≤ X ^ (1 / 3 : ℝ) * ((1 / 10 : ℝ) * X ^ (5 / 12 : ℝ) * Real.log X) :=
      mul_le_mul_of_nonneg_left hscalar (Real.rpow_nonneg hX0.le _)
    _ = _ := by
      rw [show X ^ (1 / 3 : ℝ) * ((1 / 10 : ℝ) * X ^ (5 / 12 : ℝ) * Real.log X) =
        (1 / 10 : ℝ) * (X ^ (1 / 3 : ℝ) * X ^ (5 / 12 : ℝ)) * Real.log X by ring, hprod]

/-- Outside its original arc, every denominator below H has a small model term. -/
theorem paperMinorModel_small_denominator {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    {h : ℕ} (hh : h ∈ paperMajorDenominators X) {beta : ℝ}
    (hBeta : paperArcRadius X h < |beta|) :
    ‖paperArcCoefficient h * paperContinuousTerm X beta‖ ≤
      (1 / 10 : ℝ) * X ^ (3 / 4 : ℝ) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hX4 : 4 ≤ X := by linarith
  have hh0 : 0 < h := paperMajorDenominator_pos hh
  have hp : (0 : ℝ) < h := Nat.cast_pos.mpr hh0
  have hphi : (0 : ℝ) < Nat.totient h := Nat.cast_pos.mpr (Nat.totient_pos.mpr hh0)
  have hQ : (0 : ℝ) < (⌊Real.sqrt X⌋₊ : ℝ) := by
    have h := paperSqrtFloor_ge_fraction hX
    have hroot := Real.sqrt_pos.mpr hX0
    nlinarith
  have hr : 0 < paperArcRadius X h := (paperArcRadius_pos_lt_half hX4 hh0).1
  have hBeta0 : beta ≠ 0 := abs_pos.mp (hr.trans hBeta)
  have hBetaSq : paperArcRadius X h ^ 2 ≤ beta ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hr.le (abs_nonneg beta)).mpr hBeta.le
  have hQsq : (⌊Real.sqrt X⌋₊ : ℝ) ^ 2 ≤ X := by
    have hb := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg X)) 2
    simpa only [Real.sq_sqrt hX0.le] using hb
  have hQfactor : (⌊Real.sqrt X⌋₊ : ℝ) ^ 2 / X ≤ 1 := (div_le_one hX0).mpr hQsq
  have hH : (h : ℝ) ≤ X ^ (1 / 3 : ℝ) :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hh).2).trans (Nat.floor_le (by positivity))
  have hLogh0 : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast hh0)
  have hLogh : Real.log (h : ℝ) ≤ Real.log X / 3 := by
    calc
      _ ≤ Real.log (X ^ (1 / 3 : ℝ)) := Real.log_le_log hp hH
      _ = _ := by rw [Real.log_rpow hX0]; ring
  have hHlog : (h : ℝ) * (1 + Real.log h) ≤ X ^ (1 / 3 : ℝ) * (1 + Real.log X / 3) :=
    mul_le_mul hH (by linarith) (by linarith) (by positivity)
  have hC : 25000 * Real.exp 1 / Real.pi ^ 2 ≤ (10000 : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    have he : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hpi : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
    nlinarith only [he, hpi]
  calc
    _ ≤ (1 / (Nat.totient h : ℝ)) * (10 / (4 * Real.pi ^ 2 * X * beta ^ 2)) := by
      rw [norm_mul]
      exact mul_le_mul (paperArcCoefficient_norm_le hh0) (paperContinuousTerm_quadratic_decay hX0 hBeta0)
        (norm_nonneg _) (by positivity)
    _ ≤ (1 / (Nat.totient h : ℝ)) * (10 / (4 * Real.pi ^ 2 * X * paperArcRadius X h ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left hBetaSq (by positivity)
    _ = (25000 / Real.pi ^ 2) * ((h : ℝ) / Nat.totient h) * h *
        ((⌊Real.sqrt X⌋₊ : ℝ) ^ 2 / X) := by
      unfold paperArcRadius
      field_simp
      ring
    _ ≤ (25000 / Real.pi ^ 2) * ((h : ℝ) / Nat.totient h) * h := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hQfactor
        (by positivity : 0 ≤ (25000 / Real.pi ^ 2) * ((h : ℝ) / Nat.totient h) * h)
    _ ≤ (25000 / Real.pi ^ 2) * (Real.exp 1 * (1 + Real.log h)) * h := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (paperTotientRatio_pointwise hh0) (by positivity)) hp.le
    _ = (25000 * Real.exp 1 / Real.pi ^ 2) * ((h : ℝ) * (1 + Real.log h)) := by ring
    _ ≤ 10000 * ((h : ℝ) * (1 + Real.log h)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ 10000 * X ^ (1 / 3 : ℝ) * (1 + Real.log X / 3) := by
      have h := mul_le_mul_of_nonneg_left hHlog (by norm_num : (0 : ℝ) ≤ 10000)
      nlinarith only [h]
    _ ≤ _ := paperMinorModel_small_scalar_budget hX

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperMinorModel_small_denominator
