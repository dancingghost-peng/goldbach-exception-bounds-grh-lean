import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! Exact finite rational certificate for the odd prime product through 101. -/

set_option autoImplicit false

namespace PaperAPrimeProductCertificate

set_option maxRecDepth 100000 in
theorem rational_primeProduct_through_101_gt :
    (33 / 50 : ℚ) < ∏ p ∈ (Nat.primesLE 101).filter (fun p => p ≠ 2),
      (1 - 1 / ((p : ℚ) - 1) ^ 2) := by
  decide +kernel

theorem primeProduct_through_101_gt :
    (33 / 50 : ℝ) < ∏ p ∈ (Nat.primesLE 101).filter (fun p => p ≠ 2),
      (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have h := (Rat.cast_lt (K := ℝ)).2 rational_primeProduct_through_101_gt
  push_cast at h
  simpa only [pow_two, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one] using h

theorem singular_budget_gt_thirteen_twentieths :
    (13 / 20 : ℝ) < (33 / 50) * (99 / 100) - 1 / 500 := by norm_num

end PaperAPrimeProductCertificate

#check PaperAPrimeProductCertificate.rational_primeProduct_through_101_gt
#print axioms PaperAPrimeProductCertificate.rational_primeProduct_through_101_gt
#check PaperAPrimeProductCertificate.primeProduct_through_101_gt
#print axioms PaperAPrimeProductCertificate.primeProduct_through_101_gt
#check PaperAPrimeProductCertificate.singular_budget_gt_thirteen_twentieths
#print axioms PaperAPrimeProductCertificate.singular_budget_gt_thirteen_twentieths



