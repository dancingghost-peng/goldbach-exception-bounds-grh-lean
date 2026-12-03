import PaperATotientSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Finite squarefree Euler products and finite divisor summation tools. -/

noncomputable section

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius zeta

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paper_squarefree_prefix_le_euler (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) (hNonneg : ∀ n, 0 ≤ f n)
    (hSquare : ∀ n, ¬Squarefree n → f n = 0) (H : ℕ) :
    (∑ n ∈ Icc 1 H, f n) ≤ ∏ p ∈ Nat.primesLE H, (1 + f p) := by
  classical
  let s : Finset ℕ := (Icc 1 H).filter Squarefree
  have hReduce : (∑ n ∈ Icc 1 H, f n) = ∑ n ∈ s, f n := by
    symm
    apply sum_subset (filter_subset Squarefree (Icc 1 H))
    intro n hn hnot
    apply hSquare n
    intro hsq
    exact hnot (mem_filter.mpr ⟨hn, hsq⟩)
  have hSubset : s ⊆ (primorial H).divisors := by
    intro n hn
    obtain ⟨hnRange, hnSquare⟩ := mem_filter.mp hn
    exact Nat.mem_divisors.mpr
      ⟨hnSquare.dvd_primorial.trans (primorial_dvd_primorial (mem_Icc.mp hnRange).2),
        primorial_ne_zero H⟩
  have hEuler := hf.prodPrimeFactors_one_add_of_squarefree (squarefree_primorial H)
  rw [primeFactors_primorial] at hEuler
  rw [hReduce]
  exact (sum_le_sum_of_subset_of_nonneg hSubset (fun n _ _ => hNonneg n)).trans_eq hEuler.symm

theorem paper_euler_product_le_exp_sum (f : ℕ → ℝ) (hNonneg : ∀ n, 0 ≤ f n)
    (s : Finset ℕ) : (∏ p ∈ s, (1 + f p)) ≤ Real.exp (∑ p ∈ s, f p) := by
  calc
    _ ≤ ∏ p ∈ s, Real.exp (f p) := by
      apply prod_le_prod₀
      · intro p hp
        linarith [hNonneg p]
      · intro p hp
        simpa only [add_comm] using Real.add_one_le_exp (f p)
    _ = _ := (Real.exp_sum _ _).symm

theorem paper_generic_divisor_double_sum (f : ℕ → ℝ) (H : ℕ) (b : ℕ → ℝ) :
    (∑ n ∈ Icc 1 H, b n * ∑ d ∈ n.divisors, f d) =
      ∑ d ∈ Icc 1 H, f d * ∑ n ∈ (Icc 1 H).filter (fun n => d ∣ n), b n := by
  calc
    _ = ∑ n ∈ Icc 1 H, ∑ d ∈ Icc 1 H, if d ∣ n then b n * f d else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [paper_divisors_eq_filter_Icc (mem_Icc.mp hn).1 (mem_Icc.mp hn).2,
        sum_filter, mul_sum]
      apply sum_congr rfl
      intro d hd
      split_ifs <;> simp
    _ = ∑ d ∈ Icc 1 H, ∑ n ∈ Icc 1 H, if d ∣ n then b n * f d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro n hn
      split_ifs <;> simp [mul_comm]

theorem paper_generic_divisor_mean_bound (f : ℕ → ℝ) (hNonneg : ∀ n, 0 ≤ f n)
    (H : ℕ) :
    (∑ n ∈ Icc 1 H, ∑ d ∈ n.divisors, f d) ≤
      (H : ℝ) * ∑ d ∈ Icc 1 H, f d / d := by
  have hDouble := paper_generic_divisor_double_sum f H (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at hDouble
  have hCount : ∀ d, ((Icc 1 H).filter (fun n => d ∣ n)).card = H / d := by
    intro d
    have hRange : Icc 1 H = Ioc 0 H := by ext n; simp; omega
    rw [hRange, Nat.Ioc_filter_dvd_card_eq_div]
  simp_rw [hCount] at hDouble
  rw [hDouble, mul_sum]
  apply sum_le_sum
  intro d hd
  calc
    _ ≤ f d * ((H : ℝ) / d) := mul_le_mul_of_nonneg_left Nat.cast_div_le (hNonneg d)
    _ = _ := by ring

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paper_squarefree_prefix_le_euler
#print axioms GoldbachAudit.PaperA.paper_generic_divisor_mean_bound
