import PaperABPositive
import PaperADivisorTail
import Mathlib.NumberTheory.EulerProduct.Basic

/-! Absolute convergence, the true Euler limit and the uniform B_N tail. -/

noncomputable section

open Finset Nat ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius zeta Topology

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperCoprimeAbsoluteAF_le_inverse_phi_square (N n : ℕ) :
    paperCoprimeAbsoluteAF N n ≤ 1 / (n.totient : ℝ) ^ 2 := by
  rw [paperCoprimeAbsoluteAF_apply]
  split_ifs
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> rw [h] <;> norm_num
  · positivity

theorem paperCoprimeAbsoluteAF_tail_finset_bound (N : ℕ) {T : ℕ} (hT : 0 < T)
    (s : Finset ℕ) :
    (∑ n ∈ s, paperCoprimeAbsoluteAF N (n + T + 1)) ≤ 2 * Real.exp 3 / T := by
  classical
  let r : Finset ℕ := s.image (fun n => n + T + 1)
  let M : ℕ := T + 1 + s.sup id
  have hMap : (∑ n ∈ s, paperCoprimeAbsoluteAF N (n + T + 1)) =
      ∑ m ∈ r, paperCoprimeAbsoluteAF N m := by
    dsimp only [r]
    rw [sum_image (fun a ha b hb hab => by omega)]
  have hSubset : r ⊆ Icc (T + 1) M := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    have hnSup : n ≤ s.sup id := Finset.le_sup (f := id) hn
    dsimp [M]
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hMap]
  calc
    _ ≤ ∑ n ∈ r, 1 / (n.totient : ℝ) ^ 2 :=
      sum_le_sum (fun n hn => paperCoprimeAbsoluteAF_le_inverse_phi_square N n)
    _ ≤ ∑ n ∈ Icc (T + 1) M, 1 / (n.totient : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hSubset (fun n _ _ => by positivity)
    _ ≤ _ := paper_reciprocal_totient_square_finite_tail hT M

theorem paperCoprimeAbsoluteAF_tail_summable (N : ℕ) {T : ℕ} (hT : 0 < T) :
    Summable (fun n : ℕ => paperCoprimeAbsoluteAF N (n + T + 1)) :=
  summable_of_sum_le (fun _n => paperCoprimeAbsoluteAF_nonneg N _)
    (paperCoprimeAbsoluteAF_tail_finset_bound N hT)

theorem paperCoprimeAbsoluteAF_tail_sum_le (N : ℕ) {T : ℕ} (hT : 0 < T) :
    (∑' n : ℕ, paperCoprimeAbsoluteAF N (n + T + 1)) ≤ 2 * Real.exp 3 / T :=
  Real.tsum_le_of_sum_le (fun _n => paperCoprimeAbsoluteAF_nonneg N _)
    (paperCoprimeAbsoluteAF_tail_finset_bound N hT)

theorem paperCoprimeAbsoluteAF_summable (N : ℕ) : Summable (paperCoprimeAbsoluteAF N) := by
  apply (summable_nat_add_iff 2).1
  simpa only [Nat.add_assoc, Nat.reduceAdd] using
    paperCoprimeAbsoluteAF_tail_summable N (T := 1) (by norm_num)

theorem paperCoprimeSignedAF_norm_summable (N : ℕ) :
    Summable (fun n => ‖paperCoprimeSignedAF N n‖) := by
  simpa only [Real.norm_eq_abs, paperCoprimeSignedAF_abs] using paperCoprimeAbsoluteAF_summable N

theorem paperCoprimeSignedAF_summable (N : ℕ) : Summable (paperCoprimeSignedAF N) :=
  (paperCoprimeSignedAF_norm_summable N).of_norm

def paperCoprimeMobiusPhiLimit (N : ℕ) : ℝ := ∑' n : ℕ, paperCoprimeSignedAF N n

theorem paperCoprimeSignedAF_prime_pow (N : ℕ) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    paperCoprimeSignedAF N (p ^ i) =
      if i = 0 then 1 else if i = 1 then paperCoprimeSignedAF N p else 0 := by
  rcases i with _ | i
  · simpa using (paperCoprimeSignedAF_multiplicative N).1
  by_cases hi : i = 0
  · subst i
    simp
  · simp [paperCoprimeSignedAF_apply,
      ArithmeticFunction.moebius_apply_prime_pow hp (by omega : i + 1 ≠ 0), hi]

theorem paperCoprimeSignedAF_prime_power_hasSum (N : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun i : ℕ => paperCoprimeSignedAF N (p ^ i)) (1 + paperCoprimeSignedAF N p) := by
  have h := (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).add
    (hasSum_ite_eq (1 : ℕ) (paperCoprimeSignedAF N p))
  convert h using 1
  funext i
  rw [paperCoprimeSignedAF_prime_pow N hp]
  by_cases hi0 : i = 0 <;> by_cases hi1 : i = 1 <;> simp_all

/-- The actual infinite B-series is the limit of its finite Euler products. -/
theorem paperCoprimeMobiusPhiLimit_euler (N : ℕ) :
    Tendsto (fun H : ℕ => ∏ p ∈ Nat.primesBelow H, (1 + paperCoprimeSignedAF N p))
      atTop (𝓝 (paperCoprimeMobiusPhiLimit N)) := by
  have h := (paperCoprimeSignedAF_multiplicative N).eulerProduct
    (paperCoprimeSignedAF_norm_summable N)
  have hFunctions : (fun H : ℕ => ∏ p ∈ Nat.primesBelow H,
      ∑' i : ℕ, paperCoprimeSignedAF N (p ^ i)) =
      (fun H : ℕ => ∏ p ∈ Nat.primesBelow H, (1 + paperCoprimeSignedAF N p)) := by
    funext H
    apply prod_congr rfl
    intro p hp
    exact (paperCoprimeSignedAF_prime_power_hasSum N (Nat.prime_of_mem_primesBelow hp)).tsum_eq
  rw [hFunctions] at h
  exact h

theorem paperCoprimeSignedAF_range_sum (N T : ℕ) :
    (∑ n ∈ range (T + 1), paperCoprimeSignedAF N n) = paperCoprimeMobiusPhiSum N T := by
  have hSet : Icc 1 T = (range (T + 1)).erase 0 := by ext n; simp; omega
  rw [paperCoprimeMobiusPhiSum_eq_signed_prefix, hSet,
    ← sum_erase_add (range (T + 1)) _ (by simp : 0 ∈ range (T + 1))]
  simp

/-- Uniform actual B-series tail; no tail or Euler assertion is a hypothesis. -/
theorem paperCoprimeMobiusPhiLimit_sub_prefix_abs_le (N : ℕ) {T : ℕ} (hT : 0 < T) :
    |paperCoprimeMobiusPhiLimit N - paperCoprimeMobiusPhiSum N T| ≤ 2 * Real.exp 3 / T := by
  have hSplit := (paperCoprimeSignedAF_summable N).sum_add_tsum_nat_add (T + 1)
  rw [paperCoprimeSignedAF_range_sum] at hSplit
  have hDifference : paperCoprimeMobiusPhiLimit N - paperCoprimeMobiusPhiSum N T =
      ∑' n : ℕ, paperCoprimeSignedAF N (n + T + 1) := by
    have hSplit' : paperCoprimeMobiusPhiSum N T +
        (∑' n : ℕ, paperCoprimeSignedAF N (n + T + 1)) = paperCoprimeMobiusPhiLimit N := by
      simpa only [Nat.add_assoc, paperCoprimeMobiusPhiLimit] using hSplit
    linarith
  have hNormSummable : Summable (fun n : ℕ => ‖paperCoprimeSignedAF N (n + T + 1)‖) := by
    simpa only [Real.norm_eq_abs, paperCoprimeSignedAF_abs] using
      paperCoprimeAbsoluteAF_tail_summable N hT
  rw [hDifference, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n : ℕ, ‖paperCoprimeSignedAF N (n + T + 1)‖ := norm_tsum_le_tsum_norm hNormSummable
    _ = ∑' n : ℕ, paperCoprimeAbsoluteAF N (n + T + 1) := by
      simp only [Real.norm_eq_abs, paperCoprimeSignedAF_abs]
    _ ≤ _ := paperCoprimeAbsoluteAF_tail_sum_le N hT

theorem paper_exp_three_lt_twenty_seven : Real.exp 3 < 27 := by
  have hExp : Real.exp 3 = (Real.exp 1) ^ 3 := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul (1 : ℝ) 3
  have hE := Real.exp_one_lt_three
  have hPositive := Real.exp_pos 1
  have hFactor : 0 < (3 - Real.exp 1) * ((Real.exp 1) ^ 2 + 3 * Real.exp 1 + 9) := by
    apply mul_pos (sub_pos.mpr hE)
    positivity
  rw [hExp]
  nlinarith

theorem paperCoprimeMobiusPhiLimit_sub_large_prefix_abs_lt (N : ℕ) {T : ℕ}
    (hT : 600000 ≤ T) :
    |paperCoprimeMobiusPhiLimit N - paperCoprimeMobiusPhiSum N T| < (1 / 500 : ℝ) := by
  have hTReal : (600000 : ℝ) ≤ T := by exact_mod_cast hT
  have hBound := paperCoprimeMobiusPhiLimit_sub_prefix_abs_le N (T := T) (by omega)
  have hUpper : 2 * Real.exp 3 / (T : ℝ) < (1 / 500 : ℝ) := by
    apply (div_lt_iff₀ (by linarith : (0 : ℝ) < T)).2
    nlinarith [paper_exp_three_lt_twenty_seven]
  exact hBound.trans_lt hUpper

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperCoprimeMobiusPhiLimit_euler
#print axioms GoldbachAudit.PaperA.paperCoprimeMobiusPhiLimit_euler
#check GoldbachAudit.PaperA.paperCoprimeMobiusPhiLimit_sub_large_prefix_abs_lt
#print axioms GoldbachAudit.PaperA.paperCoprimeMobiusPhiLimit_sub_large_prefix_abs_lt
