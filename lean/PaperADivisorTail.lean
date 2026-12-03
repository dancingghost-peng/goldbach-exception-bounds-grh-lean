import PaperATotientSecondMoment
import PaperAReciprocalSquares

/-! A genuine reciprocal-totient square tail from finite divisor sums. -/

noncomputable section

open Finset Nat ArithmeticFunction

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paper_finite_inverse_square_tail_le_two_div {m : ℕ} (hm : 0 < m)
    (s : Finset ℕ) (hs : ∀ n ∈ s, m ≤ n) :
    (∑ n ∈ s, 1 / (n : ℝ) ^ 2) ≤ 2 / (m : ℝ) := by
  let r : Finset ℕ := s.image (fun n => n - m)
  have hReindex : (∑ n ∈ s, 1 / (n : ℝ) ^ 2) =
      ∑ j ∈ r, 1 / ((j + m : ℕ) : ℝ) ^ 2 := by
    dsimp only [r]
    rw [sum_image (fun a ha b hb hab => by have := hs a ha; have := hs b hb; omega)]
    apply sum_congr rfl
    intro n hn
    rw [Nat.sub_add_cancel (hs n hn)]
  have hSummable : Summable (fun n : ℕ => 1 / ((n + m : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff m).2 hasSum_zeta_two.summable
  rw [hReindex]
  exact (sum_le_hasSum r (fun n _ => by positivity) hSummable.hasSum).trans
    (paper_inverse_square_tail_le_two_div m hm)

theorem paper_multiples_weighted_sum {d : ℕ} (hd : 0 < d) (M : ℕ) (b : ℕ → ℝ) :
    (∑ n ∈ (Icc 1 M).filter (fun n => d ∣ n), b n) =
      ∑ k ∈ Icc 1 (M / d), b (d * k) := by
  have hSet : (Icc 1 M).filter (fun n => d ∣ n) =
      (Icc 1 (M / d)).image (fun k => d * k) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hRange, hdn⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnM⟩ := mem_Icc.mp hRange
      refine mem_image.mpr ⟨n / d, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnM⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd
      · simpa only [mul_comm] using Nat.div_mul_cancel hdn
    · intro hn
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
      obtain ⟨hk1, hkM⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith,
        by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hkM⟩, dvd_mul_right d k⟩
  rw [hSet, sum_image (fun a ha b hb hab => mul_right_injective₀ (by omega : d ≠ 0) hab)]

theorem paper_reciprocal_square_multiples_tail {K d : ℕ} (hK : 0 < K) (hd : 0 < d) (M : ℕ) :
    (∑ n ∈ (Icc 1 M).filter (fun n => d ∣ n),
      if K < n then 1 / (n : ℝ) ^ 2 else 0) ≤ 2 / ((K : ℝ) * d) := by
  classical
  rw [paper_multiples_weighted_sum hd]
  have hTerm : ∀ k : ℕ,
      (if K < d * k then 1 / ((d * k : ℕ) : ℝ) ^ 2 else 0) =
      (1 / (d : ℝ) ^ 2) * (if K / d < k then 1 / (k : ℝ) ^ 2 else 0) := by
    intro k
    have hCondition : K / d < k ↔ K < d * k := by
      simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul hd : K / d < k ↔ K < k * d)
    by_cases hk : K / d < k
    · rw [ite_eq_left (hCondition.mp hk), ite_eq_left hk]
      simp only [Nat.cast_mul, mul_pow, one_div, mul_inv]
    · rw [ite_eq_right (by intro h; exact hk (hCondition.mpr h)), ite_eq_right hk, mul_zero]
  simp_rw [hTerm]
  rw [← mul_sum, ← sum_filter]
  let r : Finset ℕ := (Icc 1 (M / d)).filter (fun k => K / d < k)
  have hTail : (∑ k ∈ r, 1 / (k : ℝ) ^ 2) ≤ 2 / ((K / d + 1 : ℕ) : ℝ) := by
    apply paper_finite_inverse_square_tail_le_two_div (m := K / d + 1) (Nat.succ_pos _) r
    intro k hk
    have := (mem_filter.mp hk).2
    omega
  have hKReal : (0 : ℝ) < K := by exact_mod_cast hK
  have hdReal : (0 : ℝ) < d := by exact_mod_cast hd
  have hMul : K < d * (K / d + 1) := by
    have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (K / d))
    simpa only [mul_comm] using h
  have hMulReal : (K : ℝ) ≤ (d : ℝ) * ((K / d + 1 : ℕ) : ℝ) := by exact_mod_cast hMul.le
  have hDen : (K : ℝ) * d ≤ (d : ℝ) ^ 2 * ((K / d + 1 : ℕ) : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hMulReal hdReal.le]
  calc
    _ ≤ (1 / (d : ℝ) ^ 2) * (2 / ((K / d + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hTail (by positivity)
    _ = 2 / ((d : ℝ) ^ 2 * ((K / d + 1 : ℕ) : ℝ)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (mul_pos hKReal hdReal) hDen

theorem paper_totient_second_divisor_identity (n : ℕ) :
    ((n : ℝ) / n.totient) ^ 2 = ∑ d ∈ n.divisors, paperTotientSecondDivisorAF d := by
  rw [← paperTotientRatioAF_apply,
    ← ArithmeticFunction.ppow_apply (by norm_num : 0 < 2),
    paperTotientRatioSquared_eq_convolution, ArithmeticFunction.coe_mul_zeta_apply]

/-- The finite tail bound is uniform in the upper cutoff M. -/
theorem paper_reciprocal_totient_square_finite_tail {K : ℕ} (hK : 0 < K) (M : ℕ) :
    (∑ n ∈ Icc (K + 1) M, 1 / (n.totient : ℝ) ^ 2) ≤ 2 * Real.exp 3 / K := by
  classical
  have hFilter : (Icc 1 M).filter (fun n => K < n) = Icc (K + 1) M := by
    ext n
    simp only [mem_filter, mem_Icc]
    omega
  have hRewrite : (∑ n ∈ Icc (K + 1) M, 1 / (n.totient : ℝ) ^ 2) =
      ∑ n ∈ Icc 1 M, (if K < n then 1 / (n : ℝ) ^ 2 else 0) *
        ∑ d ∈ n.divisors, paperTotientSecondDivisorAF d := by
    rw [← hFilter, sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hKn : K < n
    · simp only [ite_eq_left hKn]
      rw [← paper_totient_second_divisor_identity n]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
    · simp only [ite_eq_right hKn, zero_mul]
  rw [hRewrite, paper_generic_divisor_double_sum]
  calc
    _ ≤ ∑ d ∈ Icc 1 M, paperTotientSecondDivisorAF d * (2 / ((K : ℝ) * d)) := by
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (paperTotientSecondDivisorAF_nonneg d)
      exact paper_reciprocal_square_multiples_tail hK (by have := (mem_Icc.mp hd).1; omega) M
    _ = (2 / (K : ℝ)) * ∑ d ∈ Icc 1 M, paperTotientSecondKernelAF d := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      rw [paperTotientSecondKernelAF_apply]
      ring
    _ ≤ (2 / (K : ℝ)) * Real.exp 3 :=
      mul_le_mul_of_nonneg_left (paperTotientSecondKernelAF_prefix_le_exp_three M) (by positivity)
    _ = _ := by ring

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paper_reciprocal_totient_square_finite_tail
#print axioms GoldbachAudit.PaperA.paper_reciprocal_totient_square_finite_tail
