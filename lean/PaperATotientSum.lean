import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite totient divisor expansion and the arithmetic sums used in Paper A. -/

noncomputable section

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius zeta

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperTotientAF : ArithmeticFunction ℝ :=
  ⟨fun n => (n.totient : ℝ), by simp⟩

theorem paperTotientAF_multiplicative : paperTotientAF.IsMultiplicative := by
  constructor
  · simp [paperTotientAF]
  · intro m n hmn
    simp [paperTotientAF, Nat.totient_mul hmn]

def paperTotientRatioAF : ArithmeticFunction ℝ :=
  ArithmeticFunction.pdiv (ArithmeticFunction.id : ArithmeticFunction ℝ) paperTotientAF

def paperTotientDivisorAF : ArithmeticFunction ℝ :=
  ArithmeticFunction.pdiv ((μ : ArithmeticFunction ℝ).ppow 2) paperTotientAF

theorem paperTotientRatioAF_apply (n : ℕ) :
    paperTotientRatioAF n = (n : ℝ) / n.totient := by
  rfl

theorem paperTotientDivisorAF_apply (n : ℕ) :
    paperTotientDivisorAF n = (μ n : ℝ) ^ 2 / n.totient := by
  rw [paperTotientDivisorAF, ArithmeticFunction.pdiv_apply,
    ArithmeticFunction.ppow_apply (by norm_num : 0 < 2), ArithmeticFunction.intCoe_apply]
  rfl

theorem paperTotientDivisorAF_multiplicative : paperTotientDivisorAF.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.pdiv
    (ArithmeticFunction.IsMultiplicative.ppow ArithmeticFunction.isMultiplicative_moebius.intCast)
    paperTotientAF_multiplicative

theorem paperTotientDivisorAF_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    paperTotientDivisorAF (p ^ i) =
      if i = 0 then 1 else if i = 1 then 1 / ((p : ℝ) - 1) else 0 := by
  rcases i with _ | i
  · simp [paperTotientDivisorAF_apply]
  by_cases hi : i = 0
  · subst i
    simp [paperTotientDivisorAF_apply, ArithmeticFunction.moebius_apply_prime hp,
      Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]
  · have hne : i + 1 ≠ 1 := by omega
    simp [paperTotientDivisorAF_apply,
      ArithmeticFunction.moebius_apply_prime_pow hp (by omega : i + 1 ≠ 0), hi]

theorem paperTotientRatioAF_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    paperTotientRatioAF (p ^ i) =
      if i = 0 then 1 else (p : ℝ) / ((p : ℝ) - 1) := by
  rcases i with _ | i
  · simp [paperTotientRatioAF_apply]
  · rw [paperTotientRatioAF_apply, Nat.totient_prime_pow_succ hp]
    push_cast
    rw [Nat.cast_sub hp.one_lt.le]
    simp only [Nat.cast_one, pow_succ]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp

theorem paperTotientRatioAF_eq_divisor_convolution :
    paperTotientRatioAF = paperTotientDivisorAF * (ζ : ArithmeticFunction ℝ) := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    paperTotientRatioAF
    (ArithmeticFunction.IsMultiplicative.pdiv ArithmeticFunction.isMultiplicative_id.natCast
      paperTotientAF_multiplicative)
    (paperTotientDivisorAF * (ζ : ArithmeticFunction ℝ))
    (paperTotientDivisorAF_multiplicative.mul ArithmeticFunction.isMultiplicative_zeta.natCast)).2
  intro p i hp
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
    paperTotientRatioAF_prime_pow hp]
  simp_rw [paperTotientDivisorAF_prime_pow hp]
  rcases i with _ | i
  · simp
  · have hsum : (∑ k ∈ range (i + 1 + 1),
        if k = 0 then (1 : ℝ) else if k = 1 then 1 / ((p : ℝ) - 1) else 0) =
        1 + 1 / ((p : ℝ) - 1) := by
      rw [sum_eq_add_sum_sdiff_singleton_of_mem (by simp : 0 ∈ range (i + 1 + 1))]
      rw [sum_eq_single 1]
      · simp
      · intro k hk hk1
        have hk0 : k ≠ 0 := by simpa using (mem_sdiff.mp hk).2
        simp [hk0, hk1]
      · simp
    rw [hsum]
    simp only [ite_eq_right (by omega : i + 1 ≠ 0)]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith
    field_simp
    ring

/-- The exact finite divisor identity for the genuine totient and Moebius functions. -/
theorem paper_totient_divisor_identity (n : ℕ) :
    (n : ℝ) / n.totient = ∑ d ∈ n.divisors, (μ d : ℝ) ^ 2 / d.totient := by
  rw [← paperTotientRatioAF_apply, paperTotientRatioAF_eq_divisor_convolution,
    ArithmeticFunction.coe_mul_zeta_apply]
  exact sum_congr rfl (fun d hd => paperTotientDivisorAF_apply d)

def paperTotientKernelAF : ArithmeticFunction ℝ :=
  ArithmeticFunction.pdiv paperTotientDivisorAF (ArithmeticFunction.id : ArithmeticFunction ℝ)

theorem paperTotientKernelAF_apply (n : ℕ) :
    paperTotientKernelAF n = (μ n : ℝ) ^ 2 / ((n : ℝ) * n.totient) := by
  rw [paperTotientKernelAF, ArithmeticFunction.pdiv_apply, paperTotientDivisorAF_apply]
  change (μ n : ℝ) ^ 2 / n.totient / (n : ℝ) = _
  ring

theorem paperTotientKernelAF_nonneg (n : ℕ) : 0 ≤ paperTotientKernelAF n := by
  rw [paperTotientKernelAF_apply]
  positivity

theorem paperTotientKernelAF_multiplicative : paperTotientKernelAF.IsMultiplicative :=
  paperTotientDivisorAF_multiplicative.pdiv ArithmeticFunction.isMultiplicative_id.natCast

theorem paperTotientKernelAF_prime {p : ℕ} (hp : p.Prime) :
    paperTotientKernelAF p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  rw [paperTotientKernelAF_apply, ArithmeticFunction.moebius_apply_prime hp,
    Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]
  norm_num

theorem paper_reciprocal_pair_sum_le_one (H : ℕ) :
    (∑ n ∈ Icc 2 H, 1 / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 1 := by
  have hExact : ∀ H : ℕ, 1 ≤ H →
      (∑ n ∈ Icc 2 H, 1 / ((n : ℝ) * ((n : ℝ) - 1))) = 1 - 1 / (H : ℝ) := by
    intro H hH
    induction H, hH using Nat.le_induction with
    | base => norm_num
    | succ H hH ih =>
      rw [sum_Icc_succ_top (by omega : 2 ≤ H + 1), ih]
      have h0 : (H : ℝ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
      have h1 : (H : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [h0, h1]
      ring
  by_cases hH : H = 0
  · subst H
    norm_num
  · rw [hExact H (by omega)]
    have hNonneg : 0 ≤ 1 / (H : ℝ) := by positivity
    linarith

/-- The finite squarefree Euler product is bounded by exp(1). -/
theorem paperTotientKernelAF_prime_product_le_exp_one (H : ℕ) :
    (∏ p ∈ Nat.primesLE H, (1 + paperTotientKernelAF p)) ≤ Real.exp 1 := by
  have hSum : (∑ p ∈ Nat.primesLE H, paperTotientKernelAF p) ≤ 1 := by
    calc
      _ = ∑ p ∈ Nat.primesLE H, 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
        sum_congr rfl (fun p hp => paperTotientKernelAF_prime (Nat.prime_of_mem_primesLE hp))
      _ ≤ ∑ n ∈ Icc 2 H, 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
        · intro n hn hnot
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
          exact le_of_lt (div_pos (by norm_num)
            (mul_pos (by linarith) (by linarith)))
      _ ≤ 1 := paper_reciprocal_pair_sum_le_one H
  calc
    _ ≤ ∏ p ∈ Nat.primesLE H, Real.exp (paperTotientKernelAF p) := by
      apply prod_le_prod₀
      · intro p hp
        linarith [paperTotientKernelAF_nonneg p]
      · intro p hp
        simpa only [add_comm] using Real.add_one_le_exp (paperTotientKernelAF p)
    _ = Real.exp (∑ p ∈ Nat.primesLE H, paperTotientKernelAF p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hSum

/-- A finite prefix is bounded by the divisor sum of the primorial. This
avoids assuming convergence of an infinite Euler product. -/
theorem paperTotientKernelAF_sum_le_exp_one (H : ℕ) :
    (∑ n ∈ Icc 1 H, paperTotientKernelAF n) ≤ Real.exp 1 := by
  classical
  let s : Finset ℕ := (Icc 1 H).filter Squarefree
  have hReduce : (∑ n ∈ Icc 1 H, paperTotientKernelAF n) = ∑ n ∈ s, paperTotientKernelAF n := by
    symm
    apply sum_subset (filter_subset Squarefree (Icc 1 H))
    intro n hn hnot
    have hns : ¬Squarefree n := by
      intro hsq
      exact hnot (mem_filter.mpr ⟨hn, hsq⟩)
    simp [paperTotientKernelAF_apply, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  have hSubset : s ⊆ (primorial H).divisors := by
    intro n hn
    obtain ⟨hnRange, hnSquare⟩ := mem_filter.mp hn
    apply Nat.mem_divisors.mpr
    exact ⟨hnSquare.dvd_primorial.trans (primorial_dvd_primorial (mem_Icc.mp hnRange).2),
      primorial_ne_zero H⟩
  have hEuler := paperTotientKernelAF_multiplicative.prodPrimeFactors_one_add_of_squarefree
    (squarefree_primorial H)
  rw [primeFactors_primorial] at hEuler
  rw [hReduce]
  calc
    _ ≤ ∑ n ∈ (primorial H).divisors, paperTotientKernelAF n :=
      sum_le_sum_of_subset_of_nonneg hSubset (fun n _ _ => paperTotientKernelAF_nonneg n)
    _ = ∏ p ∈ Nat.primesLE H, (1 + paperTotientKernelAF p) := hEuler.symm
    _ ≤ Real.exp 1 := paperTotientKernelAF_prime_product_le_exp_one H

theorem paperTotientDivisorAF_nonneg (n : ℕ) : 0 ≤ paperTotientDivisorAF n := by
  rw [paperTotientDivisorAF_apply]
  positivity

theorem paper_divisors_eq_filter_Icc {n H : ℕ} (hn : 1 ≤ n) (hnH : n ≤ H) :
    n.divisors = (Icc 1 H).filter (fun d => d ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hdn, hn0⟩
    have hd0 : d ≠ 0 := by intro hd; subst d; simp at hdn; omega
    exact ⟨⟨by omega, (Nat.le_of_dvd (by omega) hdn).trans hnH⟩, hdn⟩
  · rintro ⟨_, hdn⟩
    exact ⟨hdn, by omega⟩

theorem paper_divisor_double_sum (H : ℕ) :
    (∑ n ∈ Icc 1 H, (n : ℝ) / n.totient) =
      ∑ d ∈ Icc 1 H, paperTotientDivisorAF d * ((H / d : ℕ) : ℝ) := by
  have hExpand : ∀ n ∈ Icc 1 H, (n : ℝ) / n.totient =
      ∑ d ∈ Icc 1 H, if d ∣ n then paperTotientDivisorAF d else 0 := by
    intro n hn
    rw [← paperTotientRatioAF_apply, paperTotientRatioAF_eq_divisor_convolution,
      ArithmeticFunction.coe_mul_zeta_apply,
      paper_divisors_eq_filter_Icc (mem_Icc.mp hn).1 (mem_Icc.mp hn).2, sum_filter]
  calc
    _ = ∑ n ∈ Icc 1 H, ∑ d ∈ Icc 1 H, if d ∣ n then paperTotientDivisorAF d else 0 :=
      sum_congr rfl hExpand
    _ = ∑ d ∈ Icc 1 H, ∑ n ∈ Icc 1 H, if d ∣ n then paperTotientDivisorAF d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hRange : Icc 1 H = Ioc 0 H := by ext n; simp; omega
      have hCount : ((Icc 1 H).filter (fun n => d ∣ n)).card = H / d := by
        rw [hRange, Nat.Ioc_filter_dvd_card_eq_div]
      rw [← sum_filter, sum_const, hCount, nsmul_eq_mul]
      ring

/-- The finite mean totient-ratio bound, proved from the finite Euler product. -/
theorem paper_sum_totient_ratio_le_exp_one (H : ℕ) :
    (∑ n ∈ Icc 1 H, (n : ℝ) / n.totient) ≤ Real.exp 1 * H := by
  rw [paper_divisor_double_sum]
  calc
    _ ≤ ∑ d ∈ Icc 1 H, paperTotientDivisorAF d * ((H : ℝ) / d) := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (paperTotientDivisorAF_nonneg d)
    _ = (H : ℝ) * ∑ d ∈ Icc 1 H, paperTotientKernelAF d := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      rw [paperTotientKernelAF, ArithmeticFunction.pdiv_apply]
      change paperTotientDivisorAF d * ((H : ℝ) / d) =
        (H : ℝ) * (paperTotientDivisorAF d / (d : ℝ))
      ring
    _ ≤ (H : ℝ) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (paperTotientKernelAF_sum_le_exp_one H) (Nat.cast_nonneg H)
    _ = _ := mul_comm _ _

theorem paper_sum_cube_div_totient_le_exp_one (H : ℕ) :
    (∑ n ∈ Icc 1 H, (n : ℝ) ^ 3 / n.totient) ≤ Real.exp 1 * (H : ℝ) ^ 3 := by
  have hTerm : ∀ n ∈ Icc 1 H,
      (n : ℝ) ^ 3 / n.totient ≤ (H : ℝ) ^ 2 * ((n : ℝ) / n.totient) := by
    intro n hn
    have hnH : (n : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hn).2
    have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hSquare : (n : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 := by
      nlinarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
    have hRatio : (0 : ℝ) ≤ (n : ℝ) / n.totient := by positivity
    calc
      _ = (n : ℝ) ^ 2 * ((n : ℝ) / n.totient) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSquare hRatio
  calc
    _ ≤ ∑ n ∈ Icc 1 H, (H : ℝ) ^ 2 * ((n : ℝ) / n.totient) := sum_le_sum hTerm
    _ = (H : ℝ) ^ 2 * ∑ n ∈ Icc 1 H, (n : ℝ) / n.totient := (mul_sum _ _ _).symm
    _ ≤ (H : ℝ) ^ 2 * (Real.exp 1 * H) :=
      mul_le_mul_of_nonneg_left (paper_sum_totient_ratio_le_exp_one H) (sq_nonneg _)
    _ = _ := by ring

theorem paper_weighted_divisor_double_sum (H : ℕ) (b : ℕ → ℝ) :
    (∑ n ∈ Icc 1 H, b n * ((n : ℝ) / n.totient)) =
      ∑ d ∈ Icc 1 H, paperTotientDivisorAF d *
        ∑ n ∈ (Icc 1 H).filter (fun n => d ∣ n), b n := by
  calc
    _ = ∑ n ∈ Icc 1 H, ∑ d ∈ Icc 1 H,
        if d ∣ n then b n * paperTotientDivisorAF d else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [← paperTotientRatioAF_apply, paperTotientRatioAF_eq_divisor_convolution,
        ArithmeticFunction.coe_mul_zeta_apply,
        paper_divisors_eq_filter_Icc (mem_Icc.mp hn).1 (mem_Icc.mp hn).2,
        sum_filter, mul_sum]
      apply sum_congr rfl
      intro d hd
      split_ifs <;> simp
    _ = ∑ d ∈ Icc 1 H, ∑ n ∈ Icc 1 H,
        if d ∣ n then b n * paperTotientDivisorAF d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro n hn
      split_ifs <;> simp [mul_comm]

theorem paper_reciprocal_multiples_le_harmonic {d : ℕ} (hd : 0 < d) (H : ℕ) :
    (∑ n ∈ (Icc 1 H).filter (fun n => d ∣ n), 1 / (n : ℝ)) ≤
      (1 / (d : ℝ)) * (harmonic H : ℝ) := by
  have hSet : (Icc 1 H).filter (fun n => d ∣ n) =
      (Icc 1 (H / d)).image (fun k => d * k) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hRange, hdn⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnH⟩ := mem_Icc.mp hRange
      refine mem_image.mpr ⟨n / d, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd
      · exact Nat.div_le_div_right hnH
      · simpa only [mul_comm] using Nat.div_mul_cancel hdn
    · intro hn
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
      obtain ⟨hk1, hkH⟩ := mem_Icc.mp hk
      apply mem_filter.mpr
      constructor
      · apply mem_Icc.mpr
        exact ⟨by nlinarith, by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hkH⟩
      · exact dvd_mul_right d k
  have hInjective : Function.Injective (fun k : ℕ => d * k) :=
    mul_right_injective₀ (by omega : d ≠ 0)
  have hHarmonic : (∑ k ∈ Icc 1 H, 1 / (k : ℝ)) = (harmonic H : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [hSet, sum_image (fun a ha b hb hab => hInjective hab)]
  simp only [Nat.cast_mul, one_div, mul_inv]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
  rw [← hHarmonic]
  simp only [one_div]
  apply sum_le_sum_of_subset_of_nonneg
  · exact Icc_subset_Icc le_rfl (Nat.div_le_self H d)
  · intro n hn hnot
    positivity

/-- The logarithmic reciprocal-totient bound with the original exp(1) constant. -/
theorem paper_sum_reciprocal_totient_le_exp_one (H : ℕ) :
    (∑ n ∈ Icc 1 H, 1 / (n.totient : ℝ)) ≤ Real.exp 1 * (1 + Real.log H) := by
  have hRewrite : (∑ n ∈ Icc 1 H, 1 / (n.totient : ℝ)) =
      ∑ n ∈ Icc 1 H, (1 / (n : ℝ)) * ((n : ℝ) / n.totient) := by
    apply sum_congr rfl
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp hn).1; omega : n ≠ 0)
    field_simp
  have hHarmonicNonneg : (0 : ℝ) ≤ (harmonic H : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_nonneg (fun n hn => by positivity)
  rw [hRewrite, paper_weighted_divisor_double_sum]
  calc
    _ ≤ ∑ d ∈ Icc 1 H, paperTotientDivisorAF d * ((1 / (d : ℝ)) * (harmonic H : ℝ)) := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left
        (paper_reciprocal_multiples_le_harmonic (by have := (mem_Icc.mp hd).1; omega) H)
        (paperTotientDivisorAF_nonneg d)
    _ = (harmonic H : ℝ) * ∑ d ∈ Icc 1 H, paperTotientKernelAF d := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      rw [paperTotientKernelAF, ArithmeticFunction.pdiv_apply]
      change paperTotientDivisorAF d * ((1 / (d : ℝ)) * (harmonic H : ℝ)) =
        (harmonic H : ℝ) * (paperTotientDivisorAF d / (d : ℝ))
      ring
    _ ≤ (harmonic H : ℝ) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (paperTotientKernelAF_sum_le_exp_one H) hHarmonicNonneg
    _ ≤ (1 + Real.log H) * Real.exp 1 :=
      mul_le_mul_of_nonneg_right (harmonic_le_one_add_log H) (Real.exp_pos 1).le
    _ = _ := mul_comm _ _

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paper_totient_divisor_identity
#print axioms GoldbachAudit.PaperA.paper_totient_divisor_identity
#check GoldbachAudit.PaperA.paperTotientKernelAF_sum_le_exp_one
#print axioms GoldbachAudit.PaperA.paperTotientKernelAF_sum_le_exp_one
#check GoldbachAudit.PaperA.paper_sum_totient_ratio_le_exp_one
#print axioms GoldbachAudit.PaperA.paper_sum_totient_ratio_le_exp_one
#check GoldbachAudit.PaperA.paper_sum_cube_div_totient_le_exp_one
#print axioms GoldbachAudit.PaperA.paper_sum_cube_div_totient_le_exp_one
#check GoldbachAudit.PaperA.paper_sum_reciprocal_totient_le_exp_one
#print axioms GoldbachAudit.PaperA.paper_sum_reciprocal_totient_le_exp_one
