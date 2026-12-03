import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Uniform loss budget at every real scale in Paper A.  The two costs are the
actual arc-tail and prime-power expressions.  The logarithmic quotient is
controlled by Mathlib's monotonicity theorem, so the endpoint computation
applies to all real X above the stated threshold.
-/

set_option autoImplicit false

namespace GoldbachAudit.PaperA

/-- The arc-tail cost in the width-100 major-arc construction. -/
noncomputable def arcTailCost (X : ℝ) : ℝ :=
  (25 * Real.exp 1 * 100 ^ 3 / (6 * Real.pi ^ 4)) * Real.sqrt X

/-- The paper's quantitative prime-power expression. -/
noncomputable def primePowerCost (X : ℝ) : ℝ :=
  2 * Real.sqrt (2 * X) * Real.log (2 * X) ^ 2

theorem paperEndpoint_log_lt : Real.log (4 * 10 ^ 18 : ℝ) < 43 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4 * 10 ^ 18)).mpr
  have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  calc
    (4 * 10 ^ 18 : ℝ) < (271 / 100 : ℝ) ^ 43 := by norm_num
    _ ≤ (Real.exp 1) ^ 43 := pow_le_pow_left₀ (by norm_num) he 43
    _ = Real.exp 43 := by rw [← Real.exp_nat_mul]; norm_num

theorem paperEndpoint_sqrt : Real.sqrt (4 * 10 ^ 18 : ℝ) = 2000000000 := by
  rw [show (4 * 10 ^ 18 : ℝ) = (2000000000 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2000000000)]

theorem exp_four_le_paperEndpoint : Real.exp 4 ≤ (4 * 10 ^ 18 : ℝ) := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc
    Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he 4
    _ ≤ (4 * 10 ^ 18 : ℝ) := by norm_num

/-- Above exp 4, log(x)^2/sqrt(x) decreases. -/
theorem logSquareOverSqrt_le {x y : ℝ} (hx : Real.exp 4 ≤ x) (hxy : x ≤ y) :
    Real.log y ^ 2 / Real.sqrt y ≤ Real.log x ^ 2 / Real.sqrt x := by
  have hxpos : 0 < x := (Real.exp_pos 4).trans_le hx
  have hypos : 0 < y := hxpos.trans_le hxy
  have hone : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp_iff.mpr (by norm_num)
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (hone.trans (hx.trans hxy))
  have hxDomain : x ∈ Set.Ici (Real.exp ((1 / 4 : ℝ)⁻¹)) := by
    norm_num
    exact hx
  have hyDomain : y ∈ Set.Ici (Real.exp ((1 / 4 : ℝ)⁻¹)) := by
    norm_num
    exact hx.trans hxy
  have hmon := Real.log_div_self_rpow_antitoneOn (a := (1 / 4 : ℝ))
    (by norm_num) hxDomain hyDomain hxy
  have hsquared := pow_le_pow_left₀
    (div_nonneg hlog (Real.rpow_nonneg hypos.le _)) hmon 2
  have hxpow : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
    rw [← Real.rpow_mul_natCast hxpos.le]
    norm_num [Real.sqrt_eq_rpow]
  have hypow : (y ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt y := by
    rw [← Real.rpow_mul_natCast hypos.le]
    norm_num [Real.sqrt_eq_rpow]
  simpa only [div_pow, hxpow, hypow] using hsquared

theorem primePowerCost_div_scale {X : ℝ} (hX : 0 < X) :
    primePowerCost X / X = 4 * (Real.log (2 * X) ^ 2 / Real.sqrt (2 * X)) := by
  have hs : 0 < Real.sqrt (2 * X) := Real.sqrt_pos.mpr (by positivity)
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hX.ne' hs.ne').mpr
  unfold primePowerCost
  calc
    _ = 2 * Real.log (2 * X) ^ 2 * (Real.sqrt (2 * X) ^ 2) := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * X)]; ring

theorem primePowerCost_div_le {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    primePowerCost X / X ≤ 4 * 43 ^ 2 / 2000000000 := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hmon := logSquareOverSqrt_le exp_four_le_paperEndpoint
    (show (4 * 10 ^ 18 : ℝ) ≤ 2 * X by linarith)
  have hlog : Real.log (4 * 10 ^ 18 : ℝ) ^ 2 ≤ (43 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) paperEndpoint_log_lt.le 2
  rw [primePowerCost_div_scale hXpos]
  calc
    _ ≤ 4 * (Real.log (4 * 10 ^ 18 : ℝ) ^ 2 /
        Real.sqrt (4 * 10 ^ 18 : ℝ)) := mul_le_mul_of_nonneg_left hmon (by norm_num)
    _ ≤ 4 * ((43 : ℝ) ^ 2 / 2000000000) := by
      rw [paperEndpoint_sqrt]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hlog (by norm_num)) (by norm_num)
    _ = _ := by ring

theorem arcTailCoefficient_le :
    (25 * Real.exp 1 * 100 ^ 3 / (6 * Real.pi ^ 4) : ℝ) ≤
      25 * (68 / 25) * 100 ^ 3 / (6 * (157 / 50) ^ 4) := by
  have he : Real.exp 1 ≤ (68 / 25 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hp : (157 / 50 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  apply div_le_div₀ (by norm_num) (by nlinarith [he]) (by norm_num)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp 4) (by norm_num)

theorem arcTailCost_div_scale {X : ℝ} (hX : 0 < X) :
    arcTailCost X / X =
      (25 * Real.exp 1 * 100 ^ 3 / (6 * Real.pi ^ 4)) / Real.sqrt X := by
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  apply (div_eq_div_iff hX.ne' hs.ne').mpr
  unfold arcTailCost
  calc
    _ = (25 * Real.exp 1 * 100 ^ 3 / (6 * Real.pi ^ 4)) * (Real.sqrt X ^ 2) := by ring
    _ = _ := by rw [Real.sq_sqrt hX.le]

theorem arcTailCost_div_le {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    arcTailCost X / X ≤
      25 * (68 / 25 : ℝ) * 100 ^ 3 / (6 * (157 / 50) ^ 4 * 1414000000) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hs : (1414000000 : ℝ) ≤ Real.sqrt X := by
    have hsquare := Real.sq_sqrt hXpos.le
    have hnonneg := Real.sqrt_nonneg X
    nlinarith
  rw [arcTailCost_div_scale hXpos]
  calc
    _ ≤ (25 * (68 / 25 : ℝ) * 100 ^ 3 / (6 * (157 / 50) ^ 4)) /
        1414000000 := div_le_div₀ (by norm_num) arcTailCoefficient_le (by norm_num) hs
    _ = _ := by ring

/-- The actual two loss expressions obey the budget at every admissible real scale. -/
theorem paperLossBound {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    arcTailCost X + primePowerCost X ≤ (87 / 1000000 : ℝ) * X := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  apply (div_le_iff₀ hXpos).mp
  rw [add_div]
  calc
    _ ≤ 25 * (68 / 25 : ℝ) * 100 ^ 3 / (6 * (157 / 50) ^ 4 * 1414000000) +
        4 * 43 ^ 2 / 2000000000 := add_le_add (arcTailCost_div_le hX) (primePowerCost_div_le hX)
    _ ≤ (87 / 1000000 : ℝ) := by norm_num

end GoldbachAudit.PaperA
