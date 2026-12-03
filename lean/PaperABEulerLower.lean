import PaperABLimit
import PaperAPrimeProductCertificate

/-! A genuine lower Euler bound for B_N, with a finite prime certificate. -/

noncomputable section

open Finset Nat ArithmeticFunction Filter
open scoped Topology

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperEulerLoss (N p : ℕ) : ℝ := if p ∣ N then 0 else 1 / ((p : ℝ) - 1) ^ 2
def paperOddPrimeLoss (p : ℕ) : ℝ := if p = 2 then 0 else 1 / ((p : ℝ) - 1) ^ 2

theorem paper_inverse_predecessor_square_le_one (p : ℕ) :
    1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
  rcases p with _ | p
  · norm_num
  rcases p with _ | p
  · norm_num
  push_cast
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hDen : (0 : ℝ) < ((p : ℝ) + 1 + 1 - 1) ^ 2 := sq_pos_of_pos (by linarith)
  apply (div_le_iff₀ hDen).2
  nlinarith

theorem paperEulerLoss_nonneg (N p : ℕ) : 0 ≤ paperEulerLoss N p := by
  unfold paperEulerLoss
  split_ifs <;> positivity

theorem paperEulerLoss_le_inverse_square (N p : ℕ) :
    paperEulerLoss N p ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
  unfold paperEulerLoss
  split_ifs
  · positivity
  · exact le_rfl

theorem paperEulerLoss_le_one (N p : ℕ) : paperEulerLoss N p ≤ 1 :=
  (paperEulerLoss_le_inverse_square N p).trans (paper_inverse_predecessor_square_le_one p)

theorem paperOddPrimeLoss_nonneg (p : ℕ) : 0 ≤ paperOddPrimeLoss p := by
  unfold paperOddPrimeLoss
  split_ifs <;> positivity

theorem paperOddPrimeLoss_le_one (p : ℕ) : paperOddPrimeLoss p ≤ 1 := by
  unfold paperOddPrimeLoss
  split_ifs
  · norm_num
  · exact paper_inverse_predecessor_square_le_one p

theorem paperEulerLoss_le_oddPrimeLoss (N : ℕ) (hN : Even N) {p : ℕ} (hp : p.Prime) :
    paperEulerLoss N p ≤ paperOddPrimeLoss p := by
  by_cases hp2 : p = 2
  · subst p
    simp [paperEulerLoss, paperOddPrimeLoss, hN.two_dvd]
  · rw [paperOddPrimeLoss, ite_eq_right hp2]
    exact paperEulerLoss_le_inverse_square N p

theorem paper_signed_euler_factor (N : ℕ) {p : ℕ} (hp : p.Prime) :
    1 + paperCoprimeSignedAF N p = 1 - paperEulerLoss N p := by
  rw [paperCoprimeSignedAF_prime N hp]
  unfold paperEulerLoss
  split_ifs <;> ring

theorem paper_prod_one_sub_ge_one_sub_sum (s : Finset ℕ) (f : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) :
    1 - (∑ n ∈ s, f n) ≤ ∏ n ∈ s, (1 - f n) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hMul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 a))
    have hSumNonneg : 0 ≤ ∑ n ∈ s, f n := sum_nonneg (fun n hn => h0 n)
    have hCross := mul_nonneg (h0 a) hSumNonneg
    nlinarith

theorem paper_finite_inverse_squares_after (K : ℕ) (hK : 0 < K)
    (s : Finset ℕ) (hs : ∀ n ∈ s, K < n) :
    (∑ n ∈ s, 1 / (n : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  let r : Finset ℕ := s.image (fun n => n - (K + 1))
  have hReindex : (∑ n ∈ s, 1 / (n : ℝ) ^ 2) =
      ∑ j ∈ r, 1 / ((j + K + 1 : ℕ) : ℝ) ^ 2 := by
    dsimp only [r]
    rw [sum_image (fun a ha b hb hab => by have := hs a ha; have := hs b hb; omega)]
    apply sum_congr rfl
    intro n hn
    have hIndex : n - (K + 1) + K + 1 = n := by have := hs n hn; omega
    rw [hIndex]
  have hSummable : Summable (fun n : ℕ => 1 / ((n + K + 1 : ℕ) : ℝ) ^ 2) := by
    simpa only [Nat.add_assoc] using
      (summable_nat_add_iff (K + 1)).2 hasSum_zeta_two.summable
  rw [hReindex]
  exact (sum_le_hasSum r (fun n _ => by positivity) hSummable.hasSum).trans
    (paper_inverse_square_tail_integral K hK)

theorem paper_shifted_prime_square_tail_le (s : Finset ℕ) (hs : ∀ p ∈ s, 101 < p) :
    (∑ p ∈ s, 1 / ((p : ℝ) - 1) ^ 2) ≤ (1 / 100 : ℝ) := by
  let t : Finset ℕ := s.image (fun p => p - 1)
  have hImage : (∑ p ∈ s, 1 / ((p : ℝ) - 1) ^ 2) = ∑ n ∈ t, 1 / (n : ℝ) ^ 2 := by
    dsimp only [t]
    rw [sum_image (fun a ha b hb hab => by have := hs a ha; have := hs b hb; omega)]
    apply sum_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have := hs p hp; omega)]
    norm_num
  rw [hImage]
  have h := paper_finite_inverse_squares_after 100 (by norm_num) t (by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    have := hs p hp
    omega)
  simpa using h

theorem paper_odd_prime_baseline_product_gt :
    (33 / 50 : ℝ) < ∏ p ∈ Nat.primesLE 101, (1 - paperOddPrimeLoss p) := by
  have h := PaperAPrimeProductCertificate.primeProduct_through_101_gt
  have hEq : (∏ p ∈ Nat.primesLE 101, (1 - paperOddPrimeLoss p)) =
      ∏ p ∈ (Nat.primesLE 101).filter (fun p => p ≠ 2), (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [prod_filter]
    apply prod_congr rfl
    intro p hp
    by_cases hp2 : p = 2 <;> simp [paperOddPrimeLoss, hp2]
  rw [hEq]
  exact h

/-- Every finite prime product has the same explicit positive lower bound.
Omitted prime factors only increase the small-prime product. -/
theorem paperCoprimeEuler_finite_lower (N : ℕ) (hN : Even N)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (33 / 50 : ℝ) * (99 / 100) ≤ ∏ p ∈ s, (1 + paperCoprimeSignedAF N p) := by
  classical
  let a : Finset ℕ := s.filter (fun p => p ≤ 101)
  let b : Finset ℕ := s.filter (fun p => ¬p ≤ 101)
  have hASub : a ⊆ Nat.primesLE 101 := by
    intro p hp
    obtain ⟨hps, hp101⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp101, hs p hps⟩
  have hSmall : (33 / 50 : ℝ) < ∏ p ∈ a, (1 - paperEulerLoss N p) := by
    have hSubsetBound : (∏ p ∈ Nat.primesLE 101, (1 - paperOddPrimeLoss p)) ≤
        ∏ p ∈ a, (1 - paperOddPrimeLoss p) :=
      prod_le_prod_of_subset_of_le_one₀ hASub
        (fun p hp => sub_nonneg.mpr (paperOddPrimeLoss_le_one p))
        (fun p hp hnot => sub_le_self _ (paperOddPrimeLoss_nonneg p))
    have hCompare : (∏ p ∈ a, (1 - paperOddPrimeLoss p)) ≤ ∏ p ∈ a, (1 - paperEulerLoss N p) := by
      apply prod_le_prod₀
      · intro p hp
        exact sub_nonneg.mpr (paperOddPrimeLoss_le_one p)
      · intro p hp
        exact sub_le_sub_left (paperEulerLoss_le_oddPrimeLoss N hN (hs p (mem_filter.mp hp).1)) 1
    exact paper_odd_prime_baseline_product_gt.trans_le (hSubsetBound.trans hCompare)
  have hLargeSum : (∑ p ∈ b, paperEulerLoss N p) ≤ (1 / 100 : ℝ) := by
    calc
      _ ≤ ∑ p ∈ b, 1 / ((p : ℝ) - 1) ^ 2 := sum_le_sum (fun p hp => paperEulerLoss_le_inverse_square N p)
      _ ≤ _ := paper_shifted_prime_square_tail_le b (by
        intro p hp
        have := (mem_filter.mp hp).2
        omega)
  have hLarge : (99 / 100 : ℝ) ≤ ∏ p ∈ b, (1 - paperEulerLoss N p) := by
    have h := paper_prod_one_sub_ge_one_sub_sum b (paperEulerLoss N)
      (paperEulerLoss_nonneg N) (paperEulerLoss_le_one N)
    linarith
  have hSplit : (∏ p ∈ s, (1 + paperCoprimeSignedAF N p)) =
      (∏ p ∈ a, (1 - paperEulerLoss N p)) * ∏ p ∈ b, (1 - paperEulerLoss N p) := by
    have hRewrite : (∏ p ∈ s, (1 + paperCoprimeSignedAF N p)) = ∏ p ∈ s, (1 - paperEulerLoss N p) :=
      prod_congr rfl (fun p hp => paper_signed_euler_factor N (hs p hp))
    rw [hRewrite]
    exact (prod_filter_mul_prod_filter_not s (fun p => p ≤ 101) (fun p => 1 - paperEulerLoss N p)).symm
  rw [hSplit]
  exact mul_le_mul hSmall.le hLarge (by norm_num) (le_of_lt (lt_trans (by norm_num) hSmall))

theorem paperCoprimeMobiusPhiLimit_lower (N : ℕ) (hN : Even N) :
    (33 / 50 : ℝ) * (99 / 100) ≤ paperCoprimeMobiusPhiLimit N := by
  exact ge_of_tendsto' (paperCoprimeMobiusPhiLimit_euler N) (fun H =>
    paperCoprimeEuler_finite_lower N hN (Nat.primesBelow H)
      (fun p hp => Nat.prime_of_mem_primesBelow hp))

/-- The actual B_N(T) is uniformly greater than 0.65 beyond K=600000. -/
theorem paperCoprimeMobiusPhiSum_gt_thirteen_twentieths (N T : ℕ)
    (hN : Even N) (hT : 600000 ≤ T) :
    (13 / 20 : ℝ) < paperCoprimeMobiusPhiSum N T := by
  have hLimit := paperCoprimeMobiusPhiLimit_lower N hN
  have hTail := paperCoprimeMobiusPhiLimit_sub_large_prefix_abs_lt N hT
  have hUpper := (abs_lt.mp hTail).2
  have hBudget := PaperAPrimeProductCertificate.singular_budget_gt_thirteen_twentieths
  linarith

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperCoprimeMobiusPhiSum_gt_thirteen_twentieths
#print axioms GoldbachAudit.PaperA.paperCoprimeMobiusPhiSum_gt_thirteen_twentieths
