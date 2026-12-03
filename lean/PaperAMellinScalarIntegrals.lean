import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Real

namespace GoldbachAudit.PaperA

def paperPositiveExpMoment (m : ℕ) (a v : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun v : ℝ => v ^ m * Real.exp (-a * v)) v

theorem paperPositiveExpMoment_integrable (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (paperPositiveExpMoment m a) := by
  have h : IntegrableOn (fun v : ℝ => v ^ m * Real.exp (-a * v)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ)) (p := 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num) ha)
  exact h.integrable_indicator measurableSet_Ioi

theorem paperPositiveExpMoment_integral (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ v : ℝ, paperPositiveExpMoment m a v) = (m.factorial : ℝ) / a ^ (m + 1) := by
  unfold paperPositiveExpMoment
  rw [integral_indicator measurableSet_Ioi]
  have h := integral_rpow_mul_exp_neg_mul_rpow (q := (m : ℝ)) (p := 1)
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]) ha
  simp only [Real.rpow_natCast, Real.rpow_one, div_one, mul_one,
    Real.Gamma_nat_eq_factorial] at h
  rw [h]
  rw [show -((m : ℝ) + 1) = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg ha.le, Real.rpow_natCast]
  ring

theorem paper_integral_exp_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ v in a..b, Real.exp (c * v)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd (v : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (c * x) / c)
      (Real.exp (c * v)) v := by
    convert (((hasDerivAt_id v).const_mul c).exp.div_const c) using 1 <;>
      simp [hc]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hd v) ((by fun_prop : Continuous (fun v : ℝ => Real.exp (c * v))).intervalIntegrable a b)
  simpa only [sub_div] using h

theorem paper_log_three_lt_eleven_tenths : Real.log 3 < 11 / 10 := by
  linarith [Real.log_three_lt_d9]

def paperNegativeMass (v : ℝ) : ℝ :=
  (Icc (-Real.log 3) 0).indicator (fun v : ℝ => Real.exp (-v)) v

def paperNegativeLogMass (v : ℝ) : ℝ :=
  (Icc (-Real.log 3) 0).indicator (fun v : ℝ => 3 * v ^ 2) v

def paperNegativePhaseMass (v : ℝ) : ℝ :=
  (Icc (-Real.log 2) 0).indicator (fun v : ℝ => Real.exp (-3 * v)) v +
    (Icc (-Real.log 3) (-Real.log 2)).indicator
      (fun v : ℝ => Real.exp (-3 * v) * (3 - Real.exp (-v)) ^ 2) v

def paperNegativeSlopeMass (v : ℝ) : ℝ :=
  (Icc (-Real.log 3) (-Real.log 2)).indicator (fun v : ℝ => Real.exp (-3 * v)) v

theorem paperNegativeMass_integrable : Integrable paperNegativeMass := by
  exact ((by fun_prop : Continuous (fun v : ℝ => Real.exp (-v))).integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem paperNegativeLogMass_integrable : Integrable paperNegativeLogMass := by
  exact ((by fun_prop : Continuous (fun v : ℝ => 3 * v ^ 2)).integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem paperNegativePhaseMass_integrable : Integrable paperNegativePhaseMass := by
  exact (((by fun_prop : Continuous (fun v : ℝ => Real.exp (-3 * v))).integrableOn_Icc).integrable_indicator measurableSet_Icc).add
    (((by fun_prop : Continuous (fun v : ℝ => Real.exp (-3 * v) * (3 - Real.exp (-v)) ^ 2)).integrableOn_Icc).integrable_indicator measurableSet_Icc)

theorem paperNegativeSlopeMass_integrable : Integrable paperNegativeSlopeMass := by
  exact ((by fun_prop : Continuous (fun v : ℝ => Real.exp (-3 * v))).integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem paper_exp_nat_neg_mul (m : ℕ) (v : ℝ) :
    Real.exp (-(m : ℝ) * v) = Real.exp (-v) ^ m := by
  rw [show -(m : ℝ) * v = (m : ℝ) * (-v) by ring, Real.exp_nat_mul]

theorem paper_exp_neg_nat_log (m : ℕ) {u : ℝ} (hu : 0 < u) :
    Real.exp (-(m : ℝ) * (-Real.log u)) = u ^ m := by
  rw [paper_exp_nat_neg_mul, neg_neg, Real.exp_log hu]

theorem paperNegativeMass_integral : (∫ v : ℝ, paperNegativeMass v) = 2 := by
  unfold paperNegativeMass
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]),
    show (fun v : ℝ => Real.exp (-v)) = (fun v : ℝ => Real.exp ((-1) * v)) by ext; congr 1; ring,
    paper_integral_exp_mul (by norm_num : (-1 : ℝ) ≠ 0)]
  simp only [mul_zero, Real.exp_zero, neg_one_mul, neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

theorem paperNegativeLogMass_integral :
    (∫ v : ℝ, paperNegativeLogMass v) = Real.log 3 ^ 3 := by
  unfold paperNegativeLogMass
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]),
    intervalIntegral.integral_const_mul, integral_pow]
  ring

theorem paperNegativeSlopeMass_integral :
    (∫ v : ℝ, paperNegativeSlopeMass v) = 19 / 3 := by
  unfold paperNegativeSlopeMass
  have h2 := paper_exp_neg_nat_log 3 (by norm_num : (0 : ℝ) < 2)
  have h3 := paper_exp_neg_nat_log 3 (by norm_num : (0 : ℝ) < 3)
  norm_num only [Nat.cast_ofNat] at h2 h3
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)]),
    paper_integral_exp_mul (by norm_num : (-3 : ℝ) ≠ 0)]
  rw [h2, h3]
  norm_num

theorem paperNegativePhaseMass_integral :
    (∫ v : ℝ, paperNegativePhaseMass v) = 121 / 30 := by
  have h23 : -Real.log 3 ≤ -Real.log 2 := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)]
  have h20 : -Real.log 2 ≤ (0 : ℝ) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hexpand (v : ℝ) : Real.exp (-3 * v) * (3 - Real.exp (-v)) ^ 2 =
      9 * Real.exp (-3 * v) - 6 * Real.exp (-4 * v) + Real.exp (-5 * v) := by
    have h3 := paper_exp_nat_neg_mul 3 v
    have h4 := paper_exp_nat_neg_mul 4 v
    have h5 := paper_exp_nat_neg_mul 5 v
    norm_num only [Nat.cast_ofNat] at h3 h4 h5
    rw [h3, h4, h5]
    ring
  unfold paperNegativePhaseMass
  rw [MeasureTheory.integral_add
    (((by fun_prop : Continuous (fun v : ℝ => Real.exp (-3 * v))).integrableOn_Icc).integrable_indicator measurableSet_Icc)
    (((by fun_prop : Continuous (fun v : ℝ => Real.exp (-3 * v) * (3 - Real.exp (-v)) ^ 2)).integrableOn_Icc).integrable_indicator measurableSet_Icc),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h20, ← intervalIntegral.integral_of_le h23]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_add
    (((by fun_prop : Continuous (fun v : ℝ => 9 * Real.exp (-3 * v)))).intervalIntegrable _ _ |>.sub
      ((by fun_prop : Continuous (fun v : ℝ => 6 * Real.exp (-4 * v))).intervalIntegrable _ _))
    ((by fun_prop : Continuous (fun v : ℝ => Real.exp (-5 * v))).intervalIntegrable _ _),
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun v : ℝ => 9 * Real.exp (-3 * v))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun v : ℝ => 6 * Real.exp (-4 * v))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [paper_integral_exp_mul (by norm_num : (-3 : ℝ) ≠ 0),
    paper_integral_exp_mul (by norm_num : (-3 : ℝ) ≠ 0),
    paper_integral_exp_mul (by norm_num : (-4 : ℝ) ≠ 0),
    paper_integral_exp_mul (by norm_num : (-5 : ℝ) ≠ 0)]
  have h32 := paper_exp_neg_nat_log 3 (by norm_num : (0 : ℝ) < 2)
  have h33 := paper_exp_neg_nat_log 3 (by norm_num : (0 : ℝ) < 3)
  have h42 := paper_exp_neg_nat_log 4 (by norm_num : (0 : ℝ) < 2)
  have h43 := paper_exp_neg_nat_log 4 (by norm_num : (0 : ℝ) < 3)
  have h52 := paper_exp_neg_nat_log 5 (by norm_num : (0 : ℝ) < 2)
  have h53 := paper_exp_neg_nat_log 5 (by norm_num : (0 : ℝ) < 3)
  norm_num only [Nat.cast_ofNat] at h32 h33 h42 h43 h52 h53
  rw [h32, h33, h42, h43, h52, h53]
  norm_num

end GoldbachAudit.PaperA
