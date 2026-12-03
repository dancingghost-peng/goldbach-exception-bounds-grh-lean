import GoldbachAudit.Reduction
import GoldbachAudit.PaperAWeight
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators
open AddCircle MeasureTheory

namespace GoldbachAudit.PaperA

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem fourierCoeff_monomial (m n : ℤ) :
    fourierCoeff (@fourier 1 m) n = if m = n then 1 else 0 := by
  rw [← fourierCoeff_toLp]
  change fourierCoeff (fourierLp (T := (1 : ℝ)) 2 m) n = _
  rw [← fourierBasis_repr]
  have hb : fourierBasis (T := (1 : ℝ)) m = fourierLp (T := (1 : ℝ)) 2 m :=
    congrFun coe_fourierBasis m
  rw [← hb]
  rw [HilbertBasis.repr_self]
  simp [lp.single_apply, Pi.single_apply, eq_comm]

/-- A finite exponential sum on the unit circle, with arbitrary complex coefficients. -/
noncomputable def finitePrimeSum (s : Finset ℕ) (c : ℕ → ℂ)
    (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ n ∈ s, c n * fourier (n : ℤ) x

theorem finitePrimeSum_continuous (s : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (finitePrimeSum s c) :=
  continuous_finsetSum _ (fun n _ => continuous_const.mul (fourier (n : ℤ)).continuous)

theorem fourierCoeff_finiteSum {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (frequency : ι → ℤ) (n : ℤ) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) =>
      ∑ i ∈ s, c i * fourier (frequency i) x) n =
      ∑ i ∈ s, c i * (if frequency i = n then 1 else 0) := by
  unfold fourierCoeff
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum s
    (f := fun i x => fourier (-n) x * (c i * fourier (frequency i) x)) (fun i _ =>
    ((fourier (-n)).continuous.mul
      (continuous_const.mul (fourier (frequency i)).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro i hi
  have hfun : (fun x : AddCircle (1 : ℝ) =>
      fourier (-n) x * (c i * fourier (frequency i) x)) =
      (fun x => c i * (fourier (-n) x * fourier (frequency i) x)) := by
    ext x
    ring
  rw [hfun, integral_const_mul]
  change c i * fourierCoeff (@fourier 1 (frequency i)) n = _
  rw [fourierCoeff_monomial]

/-- Multiplying the actual finite exponential sum gives its finite additive convolution. -/
theorem finitePrimeSum_sq (s : Finset ℕ) (c : ℕ → ℂ) (x : AddCircle (1 : ℝ)) :
    finitePrimeSum s c x ^ 2 =
      ∑ p ∈ s.product s, (c p.1 * c p.2) * fourier ((p.1 : ℤ) + p.2) x := by
  refine Eq.trans ?_ (Finset.sum_product s s
    (fun p : ℕ × ℕ => (c p.1 * c p.2) * fourier ((p.1 : ℤ) + p.2) x)).symm
  simp only [finitePrimeSum, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [fourier_add]
  ring

theorem fourierCoeff_finitePrimeSum_sq (s : Finset ℕ) (c : ℕ → ℂ) (N : ℕ) :
    fourierCoeff (fun x => finitePrimeSum s c x ^ 2) (N : ℤ) =
      ∑ p ∈ s.product s, if p.1 + p.2 = N then c p.1 * c p.2 else 0 := by
  simp_rw [finitePrimeSum_sq]
  rw [fourierCoeff_finiteSum]
  apply Finset.sum_congr rfl
  intro p hp
  have hcast : (p.1 : ℤ) + p.2 = (N : ℤ) ↔ p.1 + p.2 = N := by omega
  simp only [hcast]
  split_ifs <;> simp

/-- If all nonzero weights are supported on primes, an actual exception has zero coefficient. -/
theorem fourierCoeff_primeSupported_sq_eq_zero (s : Finset ℕ) (c : ℕ → ℂ) (N : ℕ)
    (hsupport : ∀ n ∈ s, c n ≠ 0 → n.Prime)
    (hN : ¬ GoldbachAudit.Reduction.Represents N) :
    fourierCoeff (fun x => finitePrimeSum s c x ^ 2) (N : ℤ) = 0 := by
  rw [fourierCoeff_finitePrimeSum_sq]
  apply Finset.sum_eq_zero
  intro p hp
  by_cases hadd : p.1 + p.2 = N
  · rw [ite_eq_left hadd]
    by_contra hnonzero
    have hleft := hsupport p.1 (Finset.mem_product.mp hp).1 (mul_ne_zero_iff.mp hnonzero).1
    have hright := hsupport p.2 (Finset.mem_product.mp hp).2 (mul_ne_zero_iff.mp hnonzero).2
    exact hN ⟨p.1, p.2, hleft, hright, hadd⟩
  · rw [ite_eq_right hadd]

/-- The actual nonnegative von Mangoldt coefficient used by the manuscript. -/
noncomputable def mangoldtWeight (X : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * paperWeight ((n : ℝ) / X)

theorem mangoldtWeight_nonneg (X : ℝ) (n : ℕ) : 0 ≤ mangoldtWeight X n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (paperWeight_nonneg _)

theorem mangoldtWeight_eq_zero_of_ge (X : ℝ) (hX : 0 < X) (n : ℕ)
    (hn : 3 * X ≤ (n : ℝ)) : mangoldtWeight X n = 0 := by
  have hdiv : 3 ≤ (n : ℝ) / X := (le_div_iff₀ hX).mpr hn
  simp [mangoldtWeight, paperWeight_zero_right hdiv]

/-- Nonzero actual weights are supported on prime powers, by Mathlib's von Mangoldt definition. -/
theorem isPrimePow_of_mangoldtWeight_ne_zero (X : ℝ) (n : ℕ)
    (hn : mangoldtWeight X n ≠ 0) : IsPrimePow n :=
  ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1

/-- At an exception, any nonzero Mangoldt convolution term has a composite prime-power end. -/
theorem properPrimePower_end_of_exception (X : ℝ) (N a b : ℕ)
    (hN : ¬ GoldbachAudit.Reduction.Represents N) (hab : a + b = N)
    (hweight : mangoldtWeight X a * mangoldtWeight X b ≠ 0) :
    (IsPrimePow a ∧ ¬ a.Prime) ∨ (IsPrimePow b ∧ ¬ b.Prime) := by
  have ha := isPrimePow_of_mangoldtWeight_ne_zero X a (mul_ne_zero_iff.mp hweight).1
  have hb := isPrimePow_of_mangoldtWeight_ne_zero X b (mul_ne_zero_iff.mp hweight).2
  by_cases hprime : a.Prime
  · right
    exact ⟨hb, fun hbprime => hN ⟨a, b, hprime, hbprime, hab⟩⟩
  · exact Or.inl ⟨ha, hprime⟩

theorem exists_exponent_ge_two_of_properPrimePower (n : ℕ)
    (hn : IsPrimePow n) (hprime : ¬ n.Prime) :
    ∃ p j : ℕ, p.Prime ∧ 2 ≤ j ∧ p ^ j = n := by
  obtain ⟨p, j, hp, hj, heq⟩ := (isPrimePow_nat_iff n).mp hn
  have hj' : j ≠ 1 := by
    intro hjone
    subst j
    simp only [pow_one] at heq
    exact hprime (heq ▸ hp)
  exact ⟨p, j, hp, by omega, heq⟩

/-- Paper A's actual exponential sum, truncated at the compact support endpoint. -/
noncomputable def mangoldtSum (X : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  finitePrimeSum (Finset.range (⌊3 * X⌋₊ + 1)) (fun n => (mangoldtWeight X n : ℂ)) x

theorem mangoldtSum_continuous (X : ℝ) : Continuous (mangoldtSum X) :=
  finitePrimeSum_continuous _ _

theorem mangoldtSum_memLp (X : ℝ) (p : ENNReal) :
    MemLp (mangoldtSum X) p (haarAddCircle (T := (1 : ℝ))) :=
  (mangoldtSum_continuous X).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem mangoldtSum_eq_tsum (X : ℝ) (hX : 0 < X) (x : AddCircle (1 : ℝ)) :
    mangoldtSum X x =
      ∑' n : ℕ, (mangoldtWeight X n : ℂ) * fourier (n : ℤ) x := by
  symm
  change _ = ∑ n ∈ Finset.range (⌊3 * X⌋₊ + 1),
    (mangoldtWeight X n : ℂ) * fourier (n : ℤ) x
  apply tsum_eq_sum
  intro n hn
  have hfloor : ⌊3 * X⌋₊ < n := by
    simp only [Finset.mem_range] at hn
    omega
  have hn' : 3 * X < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hfloor
  simp [mangoldtWeight_eq_zero_of_ge X hX n hn'.le]

theorem fourierCoeff_mangoldtSum_sq (X : ℝ) (N : ℕ) :
    fourierCoeff (fun x => mangoldtSum X x ^ 2) (N : ℤ) =
      ∑ p ∈ (Finset.range (⌊3 * X⌋₊ + 1)).product
        (Finset.range (⌊3 * X⌋₊ + 1)),
        if p.1 + p.2 = N then
          (mangoldtWeight X p.1 : ℂ) * (mangoldtWeight X p.2 : ℂ) else 0 :=
  fourierCoeff_finitePrimeSum_sq _ _ _

/-- The actual convolution coefficients are real. -/
theorem fourierCoeff_mangoldtSum_sq_im (X : ℝ) (N : ℕ) :
    (fourierCoeff (fun x => mangoldtSum X x ^ 2) (N : ℤ)).im = 0 := by
  rw [fourierCoeff_mangoldtSum_sq]
  simp only [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro p hp
  split_ifs <;> simp

theorem fourierCoeff_mangoldtSum_sq_re_nonneg (X : ℝ) (N : ℕ) :
    0 ≤ (fourierCoeff (fun x => mangoldtSum X x ^ 2) (N : ℤ)).re := by
  rw [fourierCoeff_mangoldtSum_sq]
  simp only [Complex.re_sum]
  apply Finset.sum_nonneg
  intro p hp
  split_ifs
  · simpa using mul_nonneg (mangoldtWeight_nonneg X p.1) (mangoldtWeight_nonneg X p.2)
  · simp

end GoldbachAudit.PaperA
