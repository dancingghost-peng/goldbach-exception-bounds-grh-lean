import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Actual Real.log enclosures, from Mathlib's proved positive atanh-series remainder. -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace GoldbachAudit.PaperA

def paperLogAtanhPartial (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)

theorem paper_log_two_precise :
    (6931471805599453094172321214 / 10 ^ 28 : ℝ) < Real.log 2 ∧
      Real.log 2 < (6931471805599453094172321215 / 10 ^ 28 : ℝ) := by
  have hLow := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 32
  have hHigh := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 32
  rw [show (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 by norm_num] at hLow hHigh
  have hCertLow : (6931471805599453094172321214 / 10 ^ 28 : ℝ) <
      2 * paperLogAtanhPartial (1 / 3) 32 := by
    norm_num [paperLogAtanhPartial, Finset.sum_range_succ]
  have hCertHigh : 2 * (paperLogAtanhPartial (1 / 3) 32 +
      (1 / 3 : ℝ) ^ (2 * 32 + 1) / (1 - (1 / 3 : ℝ) ^ 2)) <
        (6931471805599453094172321215 / 10 ^ 28 : ℝ) := by
    norm_num [paperLogAtanhPartial, Finset.sum_range_succ]
  change paperLogAtanhPartial (1 / 3) 32 ≤ (1 / 2 : ℝ) * Real.log 2 at hLow
  change (1 / 2 : ℝ) * Real.log 2 ≤ paperLogAtanhPartial (1 / 3) 32 +
    (1 / 3 : ℝ) ^ (2 * 32 + 1) / (1 - (1 / 3 : ℝ) ^ 2) at hHigh
  constructor <;> linarith

theorem paper_log_five_fourths_precise :
    (2231435513142097557662950903 / 10 ^ 28 : ℝ) < Real.log (5 / 4) ∧
      Real.log (5 / 4) < (2231435513142097557662950904 / 10 ^ 28 : ℝ) := by
  have hLow := Real.sum_range_le_log_div (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 20
  have hHigh := Real.log_div_le_sum_range_add (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 20
  rw [show (1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ)) = 5 / 4 by norm_num] at hLow hHigh
  have hCertLow : (2231435513142097557662950903 / 10 ^ 28 : ℝ) <
      2 * paperLogAtanhPartial (1 / 9) 20 := by
    norm_num [paperLogAtanhPartial, Finset.sum_range_succ]
  have hCertHigh : 2 * (paperLogAtanhPartial (1 / 9) 20 +
      (1 / 9 : ℝ) ^ (2 * 20 + 1) / (1 - (1 / 9 : ℝ) ^ 2)) <
        (2231435513142097557662950904 / 10 ^ 28 : ℝ) := by
    norm_num [paperLogAtanhPartial, Finset.sum_range_succ]
  change paperLogAtanhPartial (1 / 9) 20 ≤ (1 / 2 : ℝ) * Real.log (5 / 4) at hLow
  change (1 / 2 : ℝ) * Real.log (5 / 4) ≤ paperLogAtanhPartial (1 / 9) 20 +
    (1 / 9 : ℝ) ^ (2 * 20 + 1) / (1 - (1 / 9 : ℝ) ^ 2) at hHigh
  constructor <;> linarith

theorem paper_log_four_quintillion_identity :
    Real.log (4 * 10 ^ 18) = 56 * Real.log 2 + 18 * Real.log (5 / 4) := by
  rw [show (4 * 10 ^ 18 : ℝ) = (2 : ℝ) ^ 56 * (5 / 4 : ℝ) ^ 18 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  norm_num

theorem paper_log_four_quintillion_precise :
    (428328260350127129311583104238 / 10 ^ 28 : ℝ) < Real.log (4 * 10 ^ 18) ∧
      Real.log (4 * 10 ^ 18) < (428328260350127129311583104312 / 10 ^ 28 : ℝ) := by
  rw [paper_log_four_quintillion_identity]
  have hTwo := paper_log_two_precise
  have hFive := paper_log_five_fourths_precise
  constructor <;> linarith

theorem paper_endpoint_floor_four_quintillion :
    ⌊(841387550000000000 / 183437884010817 : ℝ) *
      (Real.sqrt (4 * 10 ^ 18) * Real.log (4 * 10 ^ 18) ^ 3)⌋ =
        (720887065137899604 : ℤ) := by
  have hSqrt : Real.sqrt (4 * 10 ^ 18) = (2 * 10 ^ 9 : ℝ) := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr
    norm_num
  rw [hSqrt]
  obtain ⟨hLogLow, hLogHigh⟩ := paper_log_four_quintillion_precise
  have hLowCube := pow_le_pow_left₀
    (by norm_num : (0 : ℝ) ≤ 428328260350127129311583104238 / 10 ^ 28) hLogLow.le 3
  have hHighCube := pow_le_pow_left₀
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4 * 10 ^ 18)) hLogHigh.le 3
  apply Int.floor_eq_iff.mpr
  constructor
  · calc
      _ ≤ (841387550000000000 / 183437884010817 : ℝ) * (2 * 10 ^ 9) *
          (428328260350127129311583104238 / 10 ^ 28) ^ 3 := by norm_num
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hLowCube
          (by norm_num : (0 : ℝ) ≤ (841387550000000000 / 183437884010817 : ℝ) * (2 * 10 ^ 9))
        simpa only [mul_assoc] using h
  · calc
      _ ≤ (841387550000000000 / 183437884010817 : ℝ) * (2 * 10 ^ 9) *
          (428328260350127129311583104312 / 10 ^ 28) ^ 3 := by
        have h := mul_le_mul_of_nonneg_left hHighCube
          (by norm_num : (0 : ℝ) ≤ (841387550000000000 / 183437884010817 : ℝ) * (2 * 10 ^ 9))
        simpa only [mul_assoc] using h
      _ < _ := by norm_num

theorem paper_log_two_quintillion_precise :
    (421396788544527676217410783024 / 10 ^ 28 : ℝ) < Real.log (2 * 10 ^ 18) ∧
      Real.log (2 * 10 ^ 18) < (421396788544527676217410783097 / 10 ^ 28 : ℝ) := by
  have hIdentity : Real.log (2 * 10 ^ 18) = 55 * Real.log 2 + 18 * Real.log (5 / 4) := by
    rw [show (2 * 10 ^ 18 : ℝ) = (2 : ℝ) ^ 55 * (5 / 4 : ℝ) ^ 18 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  rw [hIdentity]
  have hTwo := paper_log_two_precise
  have hFive := paper_log_five_fourths_precise
  constructor <;> linarith

theorem paper_sqrt_two_quintillion_precise :
    (14142135623730950488016887242096980 / 10 ^ 25 : ℝ) < Real.sqrt (2 * 10 ^ 18) ∧
      Real.sqrt (2 * 10 ^ 18) < (14142135623730950488016887242096981 / 10 ^ 25 : ℝ) := by
  have hLowSquare : (14142135623730950488016887242096980 / 10 ^ 25 : ℝ) ^ 2 < 2 * 10 ^ 18 := by norm_num
  have hHighSquare : (2 * 10 ^ 18 : ℝ) < (14142135623730950488016887242096981 / 10 ^ 25 : ℝ) ^ 2 := by norm_num
  exact ⟨Real.lt_sqrt_of_sq_lt hLowSquare, (Real.sqrt_lt' (by norm_num)).mpr hHighSquare⟩

theorem paper_endpoint_floor_two_quintillion :
    ⌊(841387550000000000 / 183437884010817 : ℝ) *
      (Real.sqrt (2 * 10 ^ 18) * Real.log (2 * 10 ^ 18) ^ 3)⌋ =
        (485395462080828295 : ℤ) := by
  obtain ⟨hLogLow, hLogHigh⟩ := paper_log_two_quintillion_precise
  obtain ⟨hSqrtLow, hSqrtHigh⟩ := paper_sqrt_two_quintillion_precise
  have hLogNonneg : 0 ≤ Real.log (2 * 10 ^ 18) := Real.log_nonneg (by norm_num)
  have hLowCube := pow_le_pow_left₀
    (by norm_num : (0 : ℝ) ≤ 421396788544527676217410783024 / 10 ^ 28) hLogLow.le 3
  have hHighCube := pow_le_pow_left₀ hLogNonneg hLogHigh.le 3
  have hLowProduct := mul_le_mul hSqrtLow.le hLowCube (by positivity)
    (Real.sqrt_nonneg (2 * 10 ^ 18 : ℝ))
  have hHighProduct := mul_le_mul hSqrtHigh.le hHighCube (by positivity)
    (by norm_num : (0 : ℝ) ≤ 14142135623730950488016887242096981 / 10 ^ 25)
  have hLow := mul_le_mul_of_nonneg_left hLowProduct
    (by norm_num : (0 : ℝ) ≤ 841387550000000000 / 183437884010817)
  have hHigh := mul_le_mul_of_nonneg_left hHighProduct
    (by norm_num : (0 : ℝ) ≤ 841387550000000000 / 183437884010817)
  apply Int.floor_eq_iff.mpr
  constructor
  · calc
      _ ≤ (841387550000000000 / 183437884010817 : ℝ) *
          ((14142135623730950488016887242096980 / 10 ^ 25) *
            (421396788544527676217410783024 / 10 ^ 28) ^ 3) := by norm_num
      _ ≤ _ := hLow
  · calc
      _ ≤ (841387550000000000 / 183437884010817 : ℝ) *
          ((14142135623730950488016887242096981 / 10 ^ 25) *
            (421396788544527676217410783097 / 10 ^ 28) ^ 3) := hHigh
      _ < _ := by norm_num

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paper_log_four_quintillion_precise
#print axioms GoldbachAudit.PaperA.paper_log_four_quintillion_precise
#check GoldbachAudit.PaperA.paper_endpoint_floor_four_quintillion
#print axioms GoldbachAudit.PaperA.paper_endpoint_floor_four_quintillion
#check GoldbachAudit.PaperA.paper_endpoint_floor_two_quintillion
#print axioms GoldbachAudit.PaperA.paper_endpoint_floor_two_quintillion
