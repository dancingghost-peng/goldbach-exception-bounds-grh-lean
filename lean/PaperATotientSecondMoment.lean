import PaperAFiniteEuler

/-! A finite second-moment bound for n/phi(n), used for the B-series tail. -/

noncomputable section

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius zeta

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperTotientPrimeExcess (p : ℕ) : ℝ := ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1

def paperTotientSecondDivisorAF : ArithmeticFunction ℝ :=
  ((μ : ArithmeticFunction ℝ).ppow 2).pmul
    (ArithmeticFunction.prodPrimeFactors paperTotientPrimeExcess)

theorem paperTotientSecondDivisorAF_multiplicative :
    paperTotientSecondDivisorAF.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.intCast.ppow.pmul
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _)

theorem paperTotientPrimeExcess_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ paperTotientPrimeExcess p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hRatio : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) :=
    (le_div_iff₀ hp1).2 (by linarith)
  dsimp [paperTotientPrimeExcess]
  nlinarith

theorem paperTotientSecondDivisorAF_nonneg (n : ℕ) :
    0 ≤ paperTotientSecondDivisorAF n := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [paperTotientSecondDivisorAF, ArithmeticFunction.pmul_apply,
    ArithmeticFunction.ppow_apply (by norm_num : 0 < 2),
    ArithmeticFunction.prodPrimeFactors_apply hn]
  apply mul_nonneg (sq_nonneg _)
  exact prod_nonneg (fun p hp => paperTotientPrimeExcess_nonneg (Nat.prime_of_mem_primeFactors hp))

theorem paperTotientSecondDivisorAF_of_not_squarefree (n : ℕ) (hn : ¬Squarefree n) :
    paperTotientSecondDivisorAF n = 0 := by
  rw [paperTotientSecondDivisorAF, ArithmeticFunction.pmul_apply,
    ArithmeticFunction.ppow_apply (by norm_num : 0 < 2), ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
  norm_num

theorem paperTotientSecondDivisorAF_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    paperTotientSecondDivisorAF (p ^ i) =
      if i = 0 then 1 else if i = 1 then paperTotientPrimeExcess p else 0 := by
  rcases i with _ | i
  · simpa using paperTotientSecondDivisorAF_multiplicative.1
  by_cases hi : i = 0
  · subst i
    have hFactors : p.primeFactors = {p} := by
      simpa only [pow_one] using (Nat.primeFactors_prime_pow (by norm_num : (1 : ℕ) ≠ 0) hp)
    rw [pow_one, paperTotientSecondDivisorAF, ArithmeticFunction.pmul_apply,
      ArithmeticFunction.ppow_apply (by norm_num : 0 < 2),
      ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hFactors]
    norm_num
  · have hne : i + 1 ≠ 1 := by omega
    rw [paperTotientSecondDivisorAF, ArithmeticFunction.pmul_apply,
      ArithmeticFunction.ppow_apply (by norm_num : 0 < 2), ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.moebius_apply_prime_pow hp (by omega : i + 1 ≠ 0)]
    simp [hi]

theorem paperTotientRatioSquared_eq_convolution :
    paperTotientRatioAF.ppow 2 = paperTotientSecondDivisorAF * (ζ : ArithmeticFunction ℝ) := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((ArithmeticFunction.isMultiplicative_id.natCast.pdiv paperTotientAF_multiplicative).ppow) _
    (paperTotientSecondDivisorAF_multiplicative.mul ArithmeticFunction.isMultiplicative_zeta.natCast)).2
  intro p i hp
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
    ArithmeticFunction.ppow_apply (by norm_num : 0 < 2)]
  change paperTotientRatioAF (p ^ i) ^ 2 = _
  rw [paperTotientRatioAF_prime_pow hp]
  simp_rw [paperTotientSecondDivisorAF_prime_pow hp]
  rcases i with _ | i
  · simp
  · have hsum : (∑ k ∈ range (i + 1 + 1),
        if k = 0 then (1 : ℝ) else if k = 1 then paperTotientPrimeExcess p else 0) =
        1 + paperTotientPrimeExcess p := by
      rw [sum_eq_add_sum_sdiff_singleton_of_mem (by simp : 0 ∈ range (i + 1 + 1))]
      rw [sum_eq_single 1]
      · simp
      · intro k hk hk1
        have hk0 : k ≠ 0 := by simpa using (mem_sdiff.mp hk).2
        simp [hk0, hk1]
      · simp
    rw [hsum]
    simp [paperTotientPrimeExcess]

def paperTotientSecondKernelAF : ArithmeticFunction ℝ :=
  paperTotientSecondDivisorAF.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ)

theorem paperTotientSecondKernelAF_apply (n : ℕ) :
    paperTotientSecondKernelAF n = paperTotientSecondDivisorAF n / (n : ℝ) := rfl

theorem paperTotientSecondKernelAF_nonneg (n : ℕ) :
    0 ≤ paperTotientSecondKernelAF n :=
  div_nonneg (paperTotientSecondDivisorAF_nonneg n) (Nat.cast_nonneg n)

theorem paperTotientSecondKernelAF_prime_le {p : ℕ} (hp : p.Prime) :
    paperTotientSecondKernelAF p ≤ 3 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hExcess : paperTotientPrimeExcess p = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
    dsimp [paperTotientPrimeExcess]
    field_simp
    ring
  have hUpper : paperTotientPrimeExcess p ≤ 3 / ((p : ℝ) - 1) := by
    rw [hExcess]
    apply (div_le_div_iff₀ (sq_pos_of_pos hp1) hp1).2
    nlinarith [mul_nonneg hp1.le (show (0 : ℝ) ≤ (p : ℝ) - 2 by linarith)]
  rw [paperTotientSecondKernelAF_apply,
    show paperTotientSecondDivisorAF p = paperTotientPrimeExcess p from by
      simpa using paperTotientSecondDivisorAF_prime_pow hp 1]
  calc
    _ ≤ (3 / ((p : ℝ) - 1)) / (p : ℝ) := div_le_div_of_nonneg_right hUpper (Nat.cast_nonneg p)
    _ = _ := by rw [div_div]; congr 1; ring

theorem paperTotientSecondKernelAF_prefix_le_exp_three (H : ℕ) :
    (∑ n ∈ Icc 1 H, paperTotientSecondKernelAF n) ≤ Real.exp 3 := by
  have hMult : paperTotientSecondKernelAF.IsMultiplicative :=
    paperTotientSecondDivisorAF_multiplicative.pdiv ArithmeticFunction.isMultiplicative_id.natCast
  have hSquare : ∀ n, ¬Squarefree n → paperTotientSecondKernelAF n = 0 := by
    intro n hn
    rw [paperTotientSecondKernelAF_apply, paperTotientSecondDivisorAF_of_not_squarefree n hn, zero_div]
  have hSum : (∑ p ∈ Nat.primesLE H, paperTotientSecondKernelAF p) ≤ 3 := by
    calc
      _ ≤ ∑ p ∈ Nat.primesLE H, 3 / ((p : ℝ) * ((p : ℝ) - 1)) :=
        sum_le_sum (fun p hp => paperTotientSecondKernelAF_prime_le (Nat.prime_of_mem_primesLE hp))
      _ ≤ ∑ p ∈ Icc 2 H, 3 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
        · intro p hp hnot
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
          apply div_nonneg (by norm_num)
          exact mul_nonneg (Nat.cast_nonneg p) (by linarith)
      _ = 3 * ∑ p ∈ Icc 2 H, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [mul_sum]; apply sum_congr rfl; intro p hp; ring
      _ ≤ 3 * 1 := mul_le_mul_of_nonneg_left (paper_reciprocal_pair_sum_le_one H) (by norm_num)
      _ = 3 := by norm_num
  exact (paper_squarefree_prefix_le_euler _ hMult paperTotientSecondKernelAF_nonneg hSquare H).trans
    ((paper_euler_product_le_exp_sum _ paperTotientSecondKernelAF_nonneg _).trans
      (Real.exp_le_exp.mpr hSum))

theorem paper_totient_second_moment (H : ℕ) :
    (∑ n ∈ Icc 1 H, ((n : ℝ) / n.totient) ^ 2) ≤ Real.exp 3 * H := by
  have hIdentity : ∀ n : ℕ, ((n : ℝ) / n.totient) ^ 2 =
      ∑ d ∈ n.divisors, paperTotientSecondDivisorAF d := by
    intro n
    rw [← paperTotientRatioAF_apply, ← ArithmeticFunction.ppow_apply (by norm_num : 0 < 2),
      paperTotientRatioSquared_eq_convolution, ArithmeticFunction.coe_mul_zeta_apply]
  simp_rw [hIdentity]
  have hMean := paper_generic_divisor_mean_bound _ paperTotientSecondDivisorAF_nonneg H
  have hPrefix := paperTotientSecondKernelAF_prefix_le_exp_three H
  simp only [paperTotientSecondKernelAF_apply] at hPrefix
  exact hMean.trans ((mul_le_mul_of_nonneg_left hPrefix (Nat.cast_nonneg H)).trans_eq (mul_comm _ _))

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paper_totient_second_moment
#print axioms GoldbachAudit.PaperA.paper_totient_second_moment
