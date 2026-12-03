import PaperABSeries
import PaperAReciprocalSquares

/-! Positivity of every genuine finite B_N(T) for an even endpoint. -/

noncomputable section

open Finset Nat ArithmeticFunction

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperCoprimeAbsoluteAF_prime_sum_le (N T : ℕ) (hN : Even N) :
    (∑ p ∈ Nat.primesLE T, paperCoprimeAbsoluteAF N p) ≤ Real.pi ^ 2 / 6 - 1 := by
  classical
  let s : Finset ℕ := (Nat.primesLE T).filter (fun p => ¬p ∣ N)
  have hRewrite : (∑ p ∈ Nat.primesLE T, paperCoprimeAbsoluteAF N p) =
      ∑ p ∈ s, 1 / ((p : ℝ) - 1) ^ 2 := by
    dsimp only [s]
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    rw [paperCoprimeAbsoluteAF_prime N (Nat.prime_of_mem_primesLE hp)]
    by_cases hpN : p ∣ N <;> simp [hpN]
  rw [hRewrite]
  apply paper_shifted_inverse_squares_from_three
  intro p hp
  obtain ⟨hpRange, hpN⟩ := mem_filter.mp hp
  have hp2 := (Nat.prime_of_mem_primesLE hpRange).two_le
  have hne : p ≠ 2 := by intro heq; subst p; exact hpN hN.two_dvd
  omega

theorem paperCoprimeAbsoluteAF_prefix_lt_two (N T : ℕ) (hN : Even N) :
    (∑ k ∈ Icc 1 T, paperCoprimeAbsoluteAF N k) < 2 := by
  have hPrefix := paper_squarefree_prefix_le_euler _ (paperCoprimeAbsoluteAF_multiplicative N)
    (paperCoprimeAbsoluteAF_nonneg N) (paperCoprimeAbsoluteAF_of_not_squarefree N) T
  have hProduct := paper_euler_product_le_exp_sum _ (paperCoprimeAbsoluteAF_nonneg N) (Nat.primesLE T)
  exact (hPrefix.trans (hProduct.trans (Real.exp_le_exp.mpr
    (paperCoprimeAbsoluteAF_prime_sum_le N T hN)))).trans_lt paper_exp_zeta_two_minus_one_lt_two

/-- Every truncation B_N(T) with T>=1 is strictly positive. The assertion
is for the actual finite Moebius/totient sum, with no Euler-product hypothesis. -/
theorem paperCoprimeMobiusPhiSum_pos (N T : ℕ) (hN : Even N) (hT : 1 ≤ T) :
    0 < paperCoprimeMobiusPhiSum N T := by
  classical
  have hOne : 1 ∈ Icc 1 T := mem_Icc.mpr ⟨le_rfl, hT⟩
  let s : Finset ℕ := (Icc 1 T).erase 1
  have hAbsOne : paperCoprimeAbsoluteAF N 1 = 1 := (paperCoprimeAbsoluteAF_multiplicative N).1
  have hSignedOne : paperCoprimeSignedAF N 1 = 1 := (paperCoprimeSignedAF_multiplicative N).1
  have hAbsSplit : (∑ k ∈ Icc 1 T, paperCoprimeAbsoluteAF N k) =
      1 + ∑ k ∈ s, paperCoprimeAbsoluteAF N k := by
    rw [← sum_erase_add (Icc 1 T) _ hOne, hAbsOne]
    dsimp [s]
    ring
  have hLower : -(∑ k ∈ s, paperCoprimeAbsoluteAF N k) ≤
      ∑ k ∈ s, paperCoprimeSignedAF N k := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro k hk
    rw [← paperCoprimeSignedAF_abs]
    exact neg_abs_le _
  have hAbs := paperCoprimeAbsoluteAF_prefix_lt_two N T hN
  rw [hAbsSplit] at hAbs
  rw [paperCoprimeMobiusPhiSum_eq_signed_prefix, ← sum_erase_add (Icc 1 T) _ hOne, hSignedOne]
  dsimp [s] at hLower hAbs
  linarith

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperCoprimeMobiusPhiSum_pos
#print axioms GoldbachAudit.PaperA.paperCoprimeMobiusPhiSum_pos
