import GoldbachAudit.CertificateA
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import PaperAEndpointLogCertificate
import PaperAFullDyadic

/-!
The exact finite arc-width comparison and the endpoint density conversion.
All 91 candidates are evaluated by Lean's kernel, with no native decision axiom.
-/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open Finset

namespace GoldbachAudit.PaperA

def paperArcWidthMajor (d : ℕ) : ℤ :=
  ⌈(37 : ℚ) ^ 2 * (9 / 10000 + (1 + 1 / (1414000000 - 1 : ℚ)) / d)⌉

def paperArcWidthUnroundedLoss (d : ℕ) : ℚ :=
  25 * (68 / 25 : ℚ) * d ^ 3 / (6 * (157 / 50 : ℚ) ^ 4 * 1414000000) +
    2 * (283 / 200 : ℚ) * 43 ^ 2 / 1414000000

def paperArcWidthLoss (d : ℕ) : ℚ :=
  (⌈(10 ^ 6 : ℚ) * paperArcWidthUnroundedLoss d⌉ : ℤ) / (10 ^ 6 : ℚ)

def paperArcWidthEnergy (d : ℕ) : ℚ :=
  89 * 1945 / 40 + 211 * 1945 * (paperArcWidthMajor d : ℚ) /
    (100 * (1945 - (paperArcWidthMajor d : ℚ)))

def paperArcWidthCoefficient (d : ℕ) : ℚ :=
  paperArcWidthEnergy d / (39 / 40 - paperArcWidthLoss d) ^ 2

theorem paperArcWidthMajor_upper (d : ℕ) :
    (37 : ℚ) ^ 2 * (9 / 10000 + (1 + 1 / (1414000000 - 1 : ℚ)) / d) ≤
      (paperArcWidthMajor d : ℚ) := Int.le_ceil _

theorem paperArcWidthLoss_upper (d : ℕ) :
    paperArcWidthUnroundedLoss d ≤ paperArcWidthLoss d := by
  have h := Int.le_ceil ((10 ^ 6 : ℚ) * paperArcWidthUnroundedLoss d)
  unfold paperArcWidthLoss
  apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 10 ^ 6)).mpr
  simpa only [mul_comm] using h

theorem paperArcWidth_hundred_values :
    paperArcWidthMajor 100 = 15 ∧
      paperArcWidthLoss 100 = 87 / 1000000 ∧
      paperArcWidthEnergy 100 = 16827751 / 3860 ∧
      paperArcWidthCoefficient 100 = 841387550000000000 / 183437884010817 := by
  norm_num [paperArcWidthMajor, paperArcWidthLoss, paperArcWidthUnroundedLoss,
    paperArcWidthEnergy, paperArcWidthCoefficient]

theorem paperArcWidth_finite_ledger : ∀ d : Fin 91,
    paperArcWidthMajor (d.val + 10) < 1945 ∧
      0 < 39 / 40 - paperArcWidthLoss (d.val + 10) ∧
      paperArcWidthCoefficient 100 ≤ paperArcWidthCoefficient (d.val + 10) := by
  decide +kernel

theorem paperArcWidth_hundred_minimal {d : ℕ} (hd0 : 10 ≤ d) (hd1 : d ≤ 100) :
    paperArcWidthMajor d < 1945 ∧
      0 < 39 / 40 - paperArcWidthLoss d ∧
      paperArcWidthCoefficient 100 ≤ paperArcWidthCoefficient d := by
  have hd : d - 10 < 91 := by omega
  have h := paperArcWidth_finite_ledger ⟨d - 10, hd⟩
  simpa only [Nat.sub_add_cancel hd0] using h

theorem paperEndpoint_exception_fraction :
    (720887065137899604 : ℚ) / (2 * 10 ^ 18) < 1 - 6395 / 10000 := by
  norm_num

def paperEndpointEvens : Finset ℕ :=
  (Ioc (4 * 10 ^ 18) (8 * 10 ^ 18)).filter Even

theorem paperEndpointEvens_image : paperEndpointEvens =
    (Ioc (2 * 10 ^ 18) (4 * 10 ^ 18)).image (fun j : ℕ => 2 * j) := by
  ext n
  simp only [paperEndpointEvens, mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨hn0, hn1⟩, he⟩
    obtain ⟨j, rfl⟩ := even_iff_exists_two_mul.mp he
    exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, ⟨hj0, hj1⟩, rfl⟩
    exact ⟨by omega, even_two_mul j⟩

theorem paperEndpointEvens_card : paperEndpointEvens.card = 2 * 10 ^ 18 := by
  rw [paperEndpointEvens_image, card_image_of_injective _ (by
    intro a b hab
    change 2 * a = 2 * b at hab
    omega)]
  norm_num

open Classical in
theorem paperEndpoint_exceptions_eq :
    paperEndpointEvens.filter (fun n => ¬ GoldbachAudit.Reduction.Represents n) =
      dyadicExceptions (4 * 10 ^ 18) := by
  classical
  ext n
  simp only [paperEndpointEvens, mem_filter, mem_Ioc, dyadicExceptions]
  norm_num
  tauto

open Classical in
theorem paperEndpoint_represented_fraction_of_count
    (hCount : ((dyadicExceptions (4 * 10 ^ 18)).card : ℤ) ≤ 720887065137899604) :
    (6395 / 10000 : ℝ) <
      ((paperEndpointEvens.filter GoldbachAudit.Reduction.Represents).card : ℝ) /
        (paperEndpointEvens.card : ℝ) := by
  have hPartition := card_filter_add_card_filter_not
    (s := paperEndpointEvens) GoldbachAudit.Reduction.Represents
  rw [paperEndpoint_exceptions_eq, paperEndpointEvens_card] at hPartition
  have hCountR : ((dyadicExceptions (4 * 10 ^ 18)).card : ℝ) ≤
      (720887065137899604 : ℝ) := by exact_mod_cast hCount
  have hPartitionR : ((paperEndpointEvens.filter GoldbachAudit.Reduction.Represents).card : ℝ) +
      ((dyadicExceptions (4 * 10 ^ 18)).card : ℝ) = (2 * 10 ^ 18 : ℝ) := by
    exact_mod_cast hPartition
  rw [paperEndpointEvens_card]
  push_cast
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2000000000000000000)).mpr
  linarith only [hCountR, hPartitionR]

theorem paperEndpoint_exception_count_under_grh (grh : PrimitiveDirichletGRH) :
    ((dyadicExceptions (4 * 10 ^ 18)).card : ℤ) ≤ 720887065137899604 := by
  have h := dyadicCountUnderGRH_proved (X := 4 * 10 ^ 18) (by norm_num) grh
  rwa [paper_endpoint_floor_four_quintillion] at h

theorem paperEndpoint_starting_exception_count_under_grh (grh : PrimitiveDirichletGRH) :
    ((dyadicExceptions (2 * 10 ^ 18)).card : ℤ) ≤ 485395462080828295 := by
  have h := dyadicCountUnderGRH_proved (X := 2 * 10 ^ 18) (by norm_num) grh
  rwa [paper_endpoint_floor_two_quintillion] at h

open Classical in
theorem paperEndpoint_represented_fraction_under_grh (grh : PrimitiveDirichletGRH) :
    (6395 / 10000 : ℝ) <
      ((paperEndpointEvens.filter GoldbachAudit.Reduction.Represents).card : ℝ) /
        (paperEndpointEvens.card : ℝ) :=
  paperEndpoint_represented_fraction_of_count (paperEndpoint_exception_count_under_grh grh)

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperArcWidth_finite_ledger
#print axioms GoldbachAudit.PaperA.paperArcWidth_hundred_minimal
#print axioms GoldbachAudit.PaperA.paperEndpointEvens_card
#print axioms GoldbachAudit.PaperA.paperEndpoint_represented_fraction_of_count
#print axioms GoldbachAudit.PaperA.paperEndpoint_exception_count_under_grh
#print axioms GoldbachAudit.PaperA.paperEndpoint_starting_exception_count_under_grh
#print axioms GoldbachAudit.PaperA.paperEndpoint_represented_fraction_under_grh
