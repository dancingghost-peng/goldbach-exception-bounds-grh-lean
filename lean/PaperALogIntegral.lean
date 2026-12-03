import PaperADirichletEulerBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FunProp

/-!
The actual scalar logarithmic integral in Paper A's shifted-contour budget.
A Cauchy-density comparison and two explicit power tails suffice; no
unproved integral budget or Cauchy--Schwarz input is assumed.
-/

noncomputable section

set_option autoImplicit false

open Real MeasureTheory Set

namespace PaperALogIntegral

def positiveTail (t : ℝ) : ℝ := (Ioi 1).indicator (fun u : ℝ => u ^ (-3 / 2 : ℝ)) t

def doubleTail (t : ℝ) : ℝ := positiveTail t + positiveTail (-t)

theorem positiveTail_integrable : Integrable positiveTail :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
    (by norm_num : (0 : ℝ) < 1)).integrable_indicator measurableSet_Ioi

theorem positiveTail_integral : (∫ t : ℝ, positiveTail t) = 2 := by
  unfold positiveTail
  rw [integral_indicator measurableSet_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
  norm_num

theorem doubleTail_integrable : Integrable doubleTail :=
  positiveTail_integrable.add positiveTail_integrable.comp_neg

theorem doubleTail_integral : (∫ t : ℝ, doubleTail t) = 4 := by
  unfold doubleTail
  rw [integral_add positiveTail_integrable positiveTail_integrable.comp_neg,
    integral_neg_eq_self positiveTail volume, positiveTail_integral]
  norm_num

theorem doubleTail_eq (t : ℝ) :
    doubleTail t = if 1 < |t| then |t| ^ (-3 / 2 : ℝ) else 0 := by
  by_cases ht : 0 ≤ t
  · have hNeg : ¬1 < -t := by linarith
    simp [doubleTail, positiveTail, Set.indicator, abs_of_nonneg ht, hNeg]
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have hPos : ¬1 < t := by linarith
    simp [doubleTail, positiveTail, Set.indicator, abs_of_nonpos ht', hPos]

theorem log_two_le_five_sixths : Real.log 2 ≤ 5 / 6 := by
  have hA := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hB := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  have hLog : Real.log 2 = Real.log (3 / 2) + Real.log (4 / 3) := by
    rw [← Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0) (by norm_num : (4 / 3 : ℝ) ≠ 0)]
    norm_num
  rw [hLog]
  linarith

theorem log_eight_eq : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
  norm_num

/-- The logarithmic numerator is bounded by a constant on the middle and a square-root tail. -/
theorem logarithmic_pointwise_bound (t : ℝ) :
    (10 + Real.log (4 + |t|)) / (1 + t ^ 2) ≤
      (10 + 3 * Real.log 2) / (1 + t ^ 2) + doubleTail t := by
  rw [doubleTail_eq]
  have hDen : 0 < 1 + t ^ 2 := by positivity
  by_cases ht : 1 < |t|
  · rw [ite_eq_left ht]
    have hr : 0 < |t| := by linarith
    have hLog : Real.log (4 + |t|) ≤ 3 * Real.log 2 + Real.sqrt |t| := by
      calc
        Real.log (4 + |t|) ≤ Real.log (8 * |t|) :=
          Real.log_le_log (by positivity) (by linarith)
        _ = 3 * Real.log 2 + Real.log |t| := by
          rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hr.ne', log_eight_eq]
        _ ≤ 3 * Real.log 2 + Real.sqrt |t| :=
          add_le_add le_rfl (PaperADirichletFoundation.real_log_le_sqrt hr)
    have hTail : Real.sqrt |t| / (1 + t ^ 2) ≤ |t| ^ (-3 / 2 : ℝ) := by
      calc
        Real.sqrt |t| / (1 + t ^ 2) ≤ Real.sqrt |t| / |t| ^ 2 := by
          apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (sq_pos_of_pos hr)
          rw [sq_abs]
          linarith
        _ = |t| ^ (-3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hr]
          norm_num
    calc
      _ ≤ (10 + 3 * Real.log 2 + Real.sqrt |t|) / (1 + t ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) hDen.le
      _ = (10 + 3 * Real.log 2) / (1 + t ^ 2) + Real.sqrt |t| / (1 + t ^ 2) := by ring
      _ ≤ _ := add_le_add le_rfl hTail
  · rw [ite_eq_right ht, add_zero]
    have hAbs : |t| ≤ 1 := le_of_not_gt ht
    have hLog : Real.log (4 + |t|) ≤ 3 * Real.log 2 := by
      rw [← log_eight_eq]
      exact Real.log_le_log (by positivity) (by linarith)
    exact div_le_div_of_nonneg_right (by linarith) hDen.le

theorem logarithmic_majorant_integrable :
    Integrable (fun t : ℝ => (10 + 3 * Real.log 2) / (1 + t ^ 2) + doubleTail t) := by
  have h := (integrable_inv_one_add_sq.const_mul (10 + 3 * Real.log 2)).add doubleTail_integrable
  exact h.congr (Filter.Eventually.of_forall fun t => by
    simp only [Pi.add_apply, div_eq_mul_inv])

theorem logarithmic_majorant_integral :
    (∫ t : ℝ, (10 + 3 * Real.log 2) / (1 + t ^ 2) + doubleTail t) =
      (10 + 3 * Real.log 2) * Real.pi + 4 := by
  simp only [div_eq_mul_inv]
  rw [integral_add (integrable_inv_one_add_sq.const_mul _) doubleTail_integrable,
    integral_const_mul, integral_univ_inv_one_add_sq, doubleTail_integral]

/-- Absolute integrability of the actual scalar expression in the paper. -/
theorem logarithmic_integrable :
    Integrable (fun t : ℝ => (10 + Real.log (4 + |t|)) / (1 + t ^ 2)) := by
  have hCont : Continuous (fun t : ℝ => (10 + Real.log (4 + |t|)) / (1 + t ^ 2)) := by
    have hLogArg : Continuous (fun t : ℝ => 4 + |t|) := continuous_const.add continuous_abs
    have hLog : Continuous (fun t : ℝ => Real.log (4 + |t|)) :=
      hLogArg.log (fun t => (by positivity : 0 < 4 + |t|).ne')
    exact (continuous_const.add hLog).div (continuous_const.add (continuous_id.pow 2))
      (fun t => (by positivity : 0 < 1 + t ^ 2).ne')
  apply logarithmic_majorant_integrable.mono' hCont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  have hLog : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hNonneg : 0 ≤ (10 + Real.log (4 + |t|)) / (1 + t ^ 2) := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hNonneg] using logarithmic_pointwise_bound t

theorem logarithmic_integral_le_majorant :
    (∫ t : ℝ, (10 + Real.log (4 + |t|)) / (1 + t ^ 2)) ≤
      (10 + 3 * Real.log 2) * Real.pi + 4 := by
  rw [← logarithmic_majorant_integral]
  exact integral_mono logarithmic_integrable logarithmic_majorant_integrable logarithmic_pointwise_bound

/-- The exact numerical integral budget required by the squared-weight contour estimate. -/
theorem logarithmic_integral_lt_forty_four :
    (∫ t : ℝ, (10 + Real.log (4 + |t|)) / (1 + t ^ 2)) < 44 := by
  apply lt_of_le_of_lt logarithmic_integral_le_majorant
  have hLog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hCoefficient : 10 + 3 * Real.log 2 ≤ 25 / 2 := by linarith [log_two_le_five_sixths]
  have hProduct : (10 + 3 * Real.log 2) * Real.pi ≤ (25 / 2 : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_right hCoefficient Real.pi_pos.le
  nlinarith [Real.pi_lt_d2]

theorem logarithmic_integral_le_forty_four :
    (∫ t : ℝ, (10 + Real.log (4 + |t|)) / (1 + t ^ 2)) ≤ 44 :=
  logarithmic_integral_lt_forty_four.le

end PaperALogIntegral

#check PaperALogIntegral.positiveTail_integrable
#print axioms PaperALogIntegral.positiveTail_integrable
#check PaperALogIntegral.positiveTail_integral
#print axioms PaperALogIntegral.positiveTail_integral
#check PaperALogIntegral.doubleTail_integrable
#print axioms PaperALogIntegral.doubleTail_integrable
#check PaperALogIntegral.doubleTail_integral
#print axioms PaperALogIntegral.doubleTail_integral
#check PaperALogIntegral.doubleTail_eq
#print axioms PaperALogIntegral.doubleTail_eq
#check PaperALogIntegral.log_two_le_five_sixths
#print axioms PaperALogIntegral.log_two_le_five_sixths
#check PaperALogIntegral.log_eight_eq
#print axioms PaperALogIntegral.log_eight_eq
#check PaperALogIntegral.logarithmic_pointwise_bound
#print axioms PaperALogIntegral.logarithmic_pointwise_bound
#check PaperALogIntegral.logarithmic_majorant_integrable
#print axioms PaperALogIntegral.logarithmic_majorant_integrable
#check PaperALogIntegral.logarithmic_majorant_integral
#print axioms PaperALogIntegral.logarithmic_majorant_integral
#check PaperALogIntegral.logarithmic_integrable
#print axioms PaperALogIntegral.logarithmic_integrable
#check PaperALogIntegral.logarithmic_integral_le_majorant
#print axioms PaperALogIntegral.logarithmic_integral_le_majorant
#check PaperALogIntegral.logarithmic_integral_lt_forty_four
#print axioms PaperALogIntegral.logarithmic_integral_lt_forty_four
#check PaperALogIntegral.logarithmic_integral_le_forty_four
#print axioms PaperALogIntegral.logarithmic_integral_le_forty_four
