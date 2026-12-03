import GoldbachAudit.PaperAPrimeSum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Positivity

set_option autoImplicit false

open scoped BigOperators

namespace GoldbachAudit.PaperA

open Finset

/-- Proper prime powers through a natural endpoint. -/
noncomputable def properPrimePowers (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)

/-- A proper prime power has exponent at least two at its canonical prime base. -/
theorem properPrimePower_canonical_exponent {n : ℕ}
    (hn : IsPrimePow n) (hprime : ¬ n.Prime) :
    ∃ j : ℕ, 2 ≤ j ∧ n.minFac ^ j = n := by
  obtain ⟨p, j, hp, hj, heq⟩ := exists_exponent_ge_two_of_properPrimePower n hn hprime
  have hmin : n.minFac = p := by
    rw [← heq, Nat.pow_minFac (by omega : j ≠ 0), hp.minFac_eq]
  exact ⟨j, hj, by simpa [hmin] using heq⟩

theorem properPrimePower_base_le_sqrt {n M : ℕ}
    (hn : IsPrimePow n) (hprime : ¬ n.Prime) (hnM : n ≤ M) :
    n.minFac ≤ M.sqrt := by
  obtain ⟨j, hj, heq⟩ := properPrimePower_canonical_exponent hn hprime
  apply Nat.le_sqrt'.mpr
  calc
    n.minFac ^ 2 ≤ n.minFac ^ j := Nat.pow_le_pow_right (Nat.minFac_pos n) hj
    _ = n := heq
    _ ≤ M := hnM

/-- All powers of one prime below M divide its largest power below M. -/
theorem properPrimePower_dvd_log_power {M p n : ℕ} (hp : p.Prime)
    (hn : n ∈ properPrimePowers M) (hbase : n.minFac = p) :
    n ∣ p ^ Nat.log p M := by
  obtain ⟨hnrange, hnproper⟩ := Finset.mem_filter.mp hn
  have hnM : n ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hnrange)
  obtain ⟨j, hj, heq⟩ := properPrimePower_canonical_exponent hnproper.1 hnproper.2
  rw [hbase] at heq
  have hjlog : j ≤ Nat.log p M :=
    Nat.le_log_of_pow_le hp.one_lt (by simpa [heq] using hnM)
  rw [← heq]
  exact pow_dvd_pow p hjlog

/-- The Mangoldt mass in a fixed prime-base fiber is at most log M. -/
theorem properPrimePower_fiber_mass_le {M p : ℕ} (hM : 2 ≤ M) (hp : p.Prime) :
    (∑ n ∈ (properPrimePowers M).filter (fun n => n.minFac = p),
      ArithmeticFunction.vonMangoldt n) ≤ Real.log (M : ℝ) := by
  have hM0 : M ≠ 0 := by omega
  have hsubset : (properPrimePowers M).filter (fun n => n.minFac = p) ⊆
      (p ^ Nat.log p M).divisors := by
    intro n hn
    obtain ⟨hnproper, hbase⟩ := Finset.mem_filter.mp hn
    exact Nat.mem_divisors.mpr
      ⟨properPrimePower_dvd_log_power hp hnproper hbase, pow_ne_zero _ hp.ne_zero⟩
  calc
    _ ≤ ∑ n ∈ (p ^ Nat.log p M).divisors, ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro n _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log ((p ^ Nat.log p M : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log (M : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast pow_pos hp.pos (Nat.log p M))
      exact_mod_cast Nat.pow_log_le_self p hM0

/-- Total proper-prime-power Mangoldt mass has the sharp elementary square-root bound. -/
theorem properPrimePower_mass_le (M : ℕ) (hM : 2 ≤ M) :
    (∑ n ∈ properPrimePowers M, ArithmeticFunction.vonMangoldt n) ≤
      (M.sqrt : ℝ) * Real.log (M : ℝ) := by
  classical
  let bases := (Finset.Icc 1 M.sqrt).filter Nat.Prime
  have hmaps : ∀ n ∈ properPrimePowers M, n.minFac ∈ bases := by
    intro n hn
    obtain ⟨hnrange, hnproper⟩ := Finset.mem_filter.mp hn
    have hnM : n ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hnrange)
    obtain ⟨p, j, hp, hj, heq⟩ :=
      exists_exponent_ge_two_of_properPrimePower n hnproper.1 hnproper.2
    have hmin : n.minFac = p := by
      rw [← heq, Nat.pow_minFac (by omega : j ≠ 0), hp.minFac_eq]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.minFac_pos n,
      properPrimePower_base_le_sqrt hnproper.1 hnproper.2 hnM⟩, ?_⟩
    simpa [hmin] using hp
  have hcard : bases.card ≤ M.sqrt := by
    have h := Finset.card_filter_le (s := Finset.Icc 1 M.sqrt) (p := Nat.Prime)
    simpa [bases, Nat.card_Icc] using h
  calc
    _ = ∑ p ∈ bases, ∑ n ∈ (properPrimePowers M).filter (fun n => n.minFac = p),
        ArithmeticFunction.vonMangoldt n :=
      (Finset.sum_fiberwise_of_maps_to hmaps ArithmeticFunction.vonMangoldt).symm
    _ ≤ ∑ _p ∈ bases, Real.log (M : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact properPrimePower_fiber_mass_le hM (Finset.mem_filter.mp hp).2
    _ = (bases.card : ℝ) * Real.log (M : ℝ) := by simp
    _ ≤ (M.sqrt : ℝ) * Real.log (M : ℝ) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M)))

/-- The von Mangoldt contribution after removal of prime arguments. -/
noncomputable def properMangoldt (n : ℕ) : ℝ :=
  if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem properMangoldt_nonneg (n : ℕ) : 0 ≤ properMangoldt n := by
  unfold properMangoldt
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem sum_properMangoldt_eq_mass (M : ℕ) :
    (∑ n ∈ Finset.range (M + 1), properMangoldt n) =
      ∑ n ∈ properPrimePowers M, ArithmeticFunction.vonMangoldt n := by
  classical
  rw [properPrimePowers, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hprime : n.Prime
  · simp [properMangoldt, hprime]
  · by_cases hpow : IsPrimePow n
    · simp [properMangoldt, hprime, hpow]
    · have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow
      simp [properMangoldt, hprime, hpow, hz]

theorem mangoldtWeight_le_vonMangoldt (X : ℝ) (n : ℕ) :
    mangoldtWeight X n ≤ ArithmeticFunction.vonMangoldt n := by
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (paperWeight_le_one _)

theorem mangoldtWeight_le_log {N : ℕ} (X : ℝ) (hN : 2 ≤ N) (n : ℕ) (hn : n ≤ N) :
    mangoldtWeight X n ≤ Real.log (N : ℝ) := by
  apply (mangoldtWeight_le_vonMangoldt X n).trans
  by_cases hn0 : n = 0
  · subst n
    simpa using Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by exact_mod_cast hn))

/-- The actual square coefficient at a supported target is its additive antidiagonal sum. -/
theorem fourierCoeff_mangoldtSum_sq_antidiagonal {X : ℝ} (hX : 0 < X)
    (N : ℕ) (hN : (N : ℝ) ≤ 3 * X) :
    fourierCoeff (fun x => mangoldtSum X x ^ 2) (N : ℤ) =
      ∑ p ∈ Finset.antidiagonal N,
        (mangoldtWeight X p.1 : ℂ) * (mangoldtWeight X p.2 : ℂ) := by
  classical
  have hNfloor : N ≤ ⌊3 * X⌋₊ := (Nat.le_floor_iff (by positivity)).mpr hN
  have hfilter : ((Finset.range (⌊3 * X⌋₊ + 1)).product
      (Finset.range (⌊3 * X⌋₊ + 1))).filter (fun p => p.1 + p.2 = N) =
      Finset.antidiagonal N := by
    ext p
    constructor
    · intro h
      exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp h).2
    · intro h
      have hpN := Finset.mem_antidiagonal.mp h
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hpN⟩
  rw [fourierCoeff_mangoldtSum_sq, ← Finset.sum_filter, hfilter]

/-- At an exception, the coefficient of the actual smoothed sum has only
the elementary proper-prime-power loss. -/
theorem primePowerCoefficient_le {X : ℝ} (hX : 0 < X) (N : ℕ) (hN : 2 ≤ N)
    (hN3X : (N : ℝ) ≤ 3 * X) (hException : ¬ GoldbachAudit.Reduction.Represents N) :
    (fourierCoeff (fun x => mangoldtSum X x ^ 2) (N : ℤ)).re ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
  classical
  let L := Real.log (N : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hterm : ∀ p ∈ Finset.antidiagonal N,
      mangoldtWeight X p.1 * mangoldtWeight X p.2 ≤
        L * (properMangoldt p.1 + properMangoldt p.2) := by
    intro p hp
    have hpN := Finset.mem_antidiagonal.mp hp
    have hpaN : p.1 ≤ N := by omega
    have hpbN : p.2 ≤ N := by omega
    by_cases hpa : p.1.Prime
    · have hpb : ¬ p.2.Prime := fun hb => hException ⟨p.1, p.2, hpa, hb, hpN⟩
      have hfirst := mul_le_mul_of_nonneg_left (mangoldtWeight_le_vonMangoldt X p.2)
        (mangoldtWeight_nonneg X p.1)
      have hsecond := mul_le_mul_of_nonneg_right (mangoldtWeight_le_log X hN p.1 hpaN)
        (ArithmeticFunction.vonMangoldt_nonneg (n := p.2))
      simpa only [properMangoldt, ite_eq_left hpa, ite_eq_right hpb, zero_add] using hfirst.trans hsecond
    · have hfirst := mul_le_mul_of_nonneg_right (mangoldtWeight_le_vonMangoldt X p.1)
        (mangoldtWeight_nonneg X p.2)
      have hsecond := mul_le_mul_of_nonneg_left (mangoldtWeight_le_log X hN p.2 hpbN)
        (ArithmeticFunction.vonMangoldt_nonneg (n := p.1))
      have hproper : properMangoldt p.1 = ArithmeticFunction.vonMangoldt p.1 :=
        ite_eq_right hpa
      have hthird : L * properMangoldt p.1 ≤
          L * (properMangoldt p.1 + properMangoldt p.2) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (properMangoldt_nonneg p.2)) hL
      calc
        _ ≤ ArithmeticFunction.vonMangoldt p.1 * L := hfirst.trans hsecond
        _ = L * properMangoldt p.1 := by rw [hproper]; ring
        _ ≤ _ := hthird
  have hfirstSum : (∑ p ∈ Finset.antidiagonal N, properMangoldt p.1) =
      ∑ n ∈ Finset.range (N + 1), properMangoldt n := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hswap : (∑ p ∈ Finset.antidiagonal N, properMangoldt p.2) =
      ∑ p ∈ Finset.antidiagonal N, properMangoldt p.1 :=
    Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => properMangoldt p.1)
  have hmass := properPrimePower_mass_le N hN
  have hsqrt : (N.sqrt : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
  rw [fourierCoeff_mangoldtSum_sq_antidiagonal hX N hN3X]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  calc
    _ ≤ ∑ p ∈ Finset.antidiagonal N,
        L * (properMangoldt p.1 + properMangoldt p.2) := Finset.sum_le_sum hterm
    _ = 2 * L * ∑ n ∈ properPrimePowers N, ArithmeticFunction.vonMangoldt n := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hswap, hfirstSum, sum_properMangoldt_eq_mass]
      ring
    _ ≤ 2 * L * ((N.sqrt : ℝ) * L) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hsqrt (sq_nonneg L)
      dsimp [L] at *
      nlinarith only [h]

/-- Paper A's uniform dyadic prime-power loss at all actual exceptional targets. -/
theorem primePowerCoefficient_dyadic_le {X : ℝ} (hX : 0 < X)
    (N : ℕ) (hN : 2 ≤ N) (hN2X : (N : ℝ) ≤ 2 * X)
    (hException : ¬ GoldbachAudit.Reduction.Represents N) :
    (fourierCoeff (fun x => mangoldtSum X x ^ 2) (N : ℤ)).re ≤
      2 * Real.sqrt (2 * X) * Real.log (2 * X) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog := Real.log_le_log hNpos hN2X
  have hlog2 := pow_le_pow_left₀ hlog0 hlog 2
  have hsqrt := Real.sqrt_le_sqrt hN2X
  apply (primePowerCoefficient_le hX N hN (by linarith) hException).trans
  exact mul_le_mul (by nlinarith only [hsqrt]) hlog2 (sq_nonneg _)
    (by positivity)

end GoldbachAudit.PaperA
