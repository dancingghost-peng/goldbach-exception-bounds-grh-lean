import PaperAFiniteEuler
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Genuine reciprocal-square sums used in the singular-series Euler products. -/

noncomputable section

open Finset Nat Real Set MeasureTheory

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paper_finite_inverse_squares_from_two (s : Finset ℕ)
    (hs : ∀ n ∈ s, 2 ≤ n) :
    (∑ n ∈ s, 1 / (n : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 - 1 := by
  have hOne : 1 ∉ s := by intro h; have := hs 1 h; omega
  have hBound := sum_le_hasSum (insert 1 s) (fun n _ => by positivity) hasSum_zeta_two
  rw [sum_insert hOne] at hBound
  norm_num at hBound
  simp only [one_div]
  linarith

theorem paper_shifted_inverse_squares_from_three (s : Finset ℕ)
    (hs : ∀ p ∈ s, 3 ≤ p) :
    (∑ p ∈ s, 1 / ((p : ℝ) - 1) ^ 2) ≤ Real.pi ^ 2 / 6 - 1 := by
  let t : Finset ℕ := s.image (fun p => p - 1)
  have hImage : (∑ p ∈ s, 1 / ((p : ℝ) - 1) ^ 2) =
      ∑ n ∈ t, 1 / (n : ℝ) ^ 2 := by
    dsimp only [t]
    rw [sum_image (fun a ha b hb hab => by have := hs a ha; have := hs b hb; omega)]
    apply sum_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have := hs p hp; omega)]
    norm_num
  rw [hImage]
  apply paper_finite_inverse_squares_from_two
  intro n hn
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
  have := hs p hp
  omega

theorem paper_zeta_two_minus_one_lt_log_two : Real.pi ^ 2 / 6 - 1 < Real.log 2 := by
  have hPiProduct : 0 < (3.15 - Real.pi) * (3.15 + Real.pi) :=
    mul_pos (sub_pos.mpr Real.pi_lt_d2) (by linarith [Real.pi_pos])
  have hLog := Real.log_two_gt_d9
  nlinarith

theorem paper_exp_zeta_two_minus_one_lt_two : Real.exp (Real.pi ^ 2 / 6 - 1) < 2 := by
  have h := Real.exp_lt_exp.mpr paper_zeta_two_minus_one_lt_log_two
  simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h

theorem paper_inverse_square_tail_integral (K : ℕ) (hK : 0 < K) :
    (∑' n : ℕ, 1 / ((n + K + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  have hKReal : (0 : ℝ) < K := by exact_mod_cast hK
  have hAnti : AntitoneOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ici (K : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hKReal.trans_le hx) hxy (by norm_num)
  have hIntegral := AntitoneOn.tsum_comp_add_le_integral K hAnti
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hKReal)
    (fun x hx => Real.rpow_nonneg (by linarith [show (K : ℝ) < x from hx]) _)
  have hValue : (∫ x : ℝ in Ioi (K : ℝ), x ^ (-2 : ℝ)) = 1 / (K : ℝ) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hKReal]
    norm_num [Real.rpow_neg_one]
  rw [hValue] at hIntegral
  have hRpow : ∀ n : ℕ, (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
    intro n
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg n) (2 : ℝ), Real.rpow_two]
    simp only [one_div]
  simpa only [hRpow] using hIntegral

theorem paper_inverse_square_tail_le_two_div (m : ℕ) (hm : 0 < m) :
    (∑' n : ℕ, 1 / ((n + m : ℕ) : ℝ) ^ 2) ≤ 2 / (m : ℝ) := by
  have hSummable : Summable (fun n : ℕ => 1 / ((n + m : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff m).2 hasSum_zeta_two.summable
  have hTail := paper_inverse_square_tail_integral m hm
  have hSplit := hSummable.tsum_eq_zero_add
  have hRearrange : (∑' n : ℕ, 1 / ((n + m : ℕ) : ℝ) ^ 2) =
      1 / (m : ℝ) ^ 2 + ∑' n : ℕ, 1 / ((n + m + 1 : ℕ) : ℝ) ^ 2 := by
    simpa only [zero_add, Nat.add_assoc, Nat.add_comm 1 m] using hSplit
  rw [hRearrange]
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hInv : 1 / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) := by
    apply one_div_le_one_div_of_le (by linarith : (0 : ℝ) < m)
    nlinarith
  calc
    _ ≤ 1 / (m : ℝ) ^ 2 + 1 / (m : ℝ) := add_le_add le_rfl hTail
    _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) := add_le_add hInv le_rfl
    _ = _ := by ring

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paper_exp_zeta_two_minus_one_lt_two
#print axioms GoldbachAudit.PaperA.paper_inverse_square_tail_le_two_div
