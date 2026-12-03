import PaperAMajorArcBudget
import PaperATotientSum

/-! Elementary bounds for the continuous model in the minor-arc argument. -/

noncomputable section

open Finset Set
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperTotientRatio_pointwise {h : ℕ} (hh : 0 < h) :
    (h : ℝ) / (Nat.totient h : ℝ) ≤ Real.exp 1 * (1 + Real.log h) := by
  rw [paper_totient_divisor_identity]
  calc
    _ ≤ ∑ d ∈ h.divisors, 1 / (Nat.totient d : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hsqZ : ArithmeticFunction.moebius d ^ 2 ≤ (1 : ℤ) := by
        rw [ArithmeticFunction.moebius_sq]
        split_ifs <;> norm_num
      have hsq : (ArithmeticFunction.moebius d : ℝ) ^ 2 ≤ 1 := by exact_mod_cast hsqZ
      exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)
    _ ≤ ∑ d ∈ Icc 1 h, 1 / (Nat.totient d : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hd)⟩
      · intro d hd _
        positivity
    _ ≤ _ := paper_sum_reciprocal_totient_le_exp_one h

theorem paperArcCoefficient_norm_le {h : ℕ} (hh : 0 < h) :
    ‖paperArcCoefficient h‖ ≤ 1 / (Nat.totient h : ℝ) := by
  have hp : (0 : ℝ) < Nat.totient h := Nat.cast_pos.mpr (Nat.totient_pos.mpr hh)
  have hmu : |((ArithmeticFunction.moebius h : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := h))
  simp only [paperArcCoefficient, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right hmu hp.le

theorem paperOneAddLog_div_antitone {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    (1 + Real.log b) / b ≤ (1 + Real.log a) / a := by
  have ha0 : 0 < a := (Real.exp_pos 1).trans_le ha
  have hlog := Real.log_div_self_antitoneOn
    (show a ∈ Ici (Real.exp 1) from ha) (show b ∈ Ici (Real.exp 1) from ha.trans hab) hab
  have hinv := one_div_le_one_div_of_le ha0 hab
  calc
    _ = 1 / b + Real.log b / b := by ring
    _ ≤ 1 / a + Real.log a / a := add_le_add hinv hlog
    _ = _ := by ring

theorem paperTwelfthRoot_ge_thirty {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    (30 : ℝ) ≤ X ^ (1 / 12 : ℝ) := by
  rw [show (1 / 12 : ℝ) = (12 : ℝ)⁻¹ by norm_num]
  apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 30)
    (by linarith : 0 ≤ X) (by norm_num : (0 : ℝ) < 12)).mpr
  norm_num [Real.rpow_natCast]
  linarith

theorem paperMinorModel_large_scalar_budget {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    3 * Real.exp 1 * X ^ (2 / 3 : ℝ) * (1 + Real.log X / 3) ≤
      (1 / 10 : ℝ) * X ^ (3 / 4 : ℝ) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hlog := paperScale_log_ge_42 hX
  have hRoot := paperTwelfthRoot_ge_thirty hX
  have he : Real.exp 1 ≤ (68 / 25 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hExp := mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ 3 + Real.log X)
  have hRootMul := mul_le_mul_of_nonneg_right hRoot (by linarith : 0 ≤ Real.log X)
  have hscalar : 3 * Real.exp 1 * (1 + Real.log X / 3) ≤
      (1 / 10 : ℝ) * X ^ (1 / 12 : ℝ) * Real.log X := by
    nlinarith only [hExp, hRootMul, hlog]
  have hprod : X ^ (2 / 3 : ℝ) * X ^ (1 / 12 : ℝ) = X ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hX0]
    norm_num
  calc
    _ = X ^ (2 / 3 : ℝ) * (3 * Real.exp 1 * (1 + Real.log X / 3)) := by ring
    _ ≤ X ^ (2 / 3 : ℝ) * ((1 / 10 : ℝ) * X ^ (1 / 12 : ℝ) * Real.log X) :=
      mul_le_mul_of_nonneg_left hscalar (Real.rpow_nonneg hX0.le _)
    _ = _ := by rw [show X ^ (2 / 3 : ℝ) * ((1 / 10 : ℝ) * X ^ (1 / 12 : ℝ) * Real.log X) =
        (1 / 10 : ℝ) * (X ^ (2 / 3 : ℝ) * X ^ (1 / 12 : ℝ)) * Real.log X by ring, hprod]

/-- Every denominator beyond the actual cutoff has a small continuous main term. -/
theorem paperMinorModel_large_denominator {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    {h : ℕ} (hh : 0 < h) (hCutoff : ⌊X ^ (1 / 3 : ℝ)⌋₊ < h) (beta : ℝ) :
    ‖paperArcCoefficient h * paperContinuousTerm X beta‖ ≤
      (1 / 10 : ℝ) * X ^ (3 / 4 : ℝ) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hp : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hphi : (0 : ℝ) < Nat.totient h := Nat.cast_pos.mpr (Nat.totient_pos.mpr hh)
  have hCube0 : 0 < X ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hCube3 : (3 : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
    rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 3) hX0.le
      (by norm_num : (0 : ℝ) < 3)).mpr
    norm_num [Real.rpow_natCast]
    linarith
  have he : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hReal : X ^ (1 / 3 : ℝ) ≤ (h : ℝ) :=
    ((Nat.floor_lt (Real.rpow_nonneg hX0.le _)).mp hCutoff).le
  have hLogRatio := paperOneAddLog_div_antitone (he.trans hCube3) hReal
  have hProd : X ^ (2 / 3 : ℝ) * X ^ (1 / 3 : ℝ) = X := by
    rw [← Real.rpow_add hX0]
    norm_num
  have hDivide : X / X ^ (1 / 3 : ℝ) = X ^ (2 / 3 : ℝ) :=
    (div_eq_iff hCube0.ne').mpr hProd.symm
  calc
    _ ≤ (1 / (Nat.totient h : ℝ)) * (3 * X) := by
      rw [norm_mul]
      exact mul_le_mul (paperArcCoefficient_norm_le hh)
        (by simpa only [abs_of_pos hX0] using paperContinuousTerm_norm X beta)
        (norm_nonneg _) (by positivity)
    _ = 3 * X * (((h : ℝ) / (Nat.totient h : ℝ)) / h) := by
      field_simp
    _ ≤ 3 * X * ((Real.exp 1 * (1 + Real.log h)) / h) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (paperTotientRatio_pointwise hh) hp.le) (by positivity)
    _ = (3 * X * Real.exp 1) * ((1 + Real.log h) / h) := by ring
    _ ≤ (3 * X * Real.exp 1) * ((1 + Real.log (X ^ (1 / 3 : ℝ))) / X ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hLogRatio (by positivity)
    _ = 3 * Real.exp 1 * X ^ (2 / 3 : ℝ) * (1 + Real.log X / 3) := by
      rw [Real.log_rpow hX0]
      calc
        _ = 3 * Real.exp 1 * (X / X ^ (1 / 3 : ℝ)) * (1 + Real.log X / 3) := by ring
        _ = _ := by rw [hDivide]
    _ ≤ _ := paperMinorModel_large_scalar_budget hX

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperMinorModel_large_denominator
