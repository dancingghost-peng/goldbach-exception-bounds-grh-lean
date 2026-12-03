import PaperARamanujanDivisors

/-! Exact finite gcd decomposition of the actual truncated singular series. -/

noncomputable section

open Finset
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperSingularTerm (h N : ℕ) : ℝ :=
  (paperArcCoefficient h ^ 2 * paperRamanujanSum h N).re

theorem paperSingularTerm_eq_zero_of_not_squarefree {h : ℕ} (hsf : ¬ Squarefree h) (N : ℕ) :
    paperSingularTerm h N = 0 := by
  simp [paperSingularTerm, paperArcCoefficient,
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

theorem paperSingularTerm_squarefree {h : ℕ} (hsf : Squarefree h) (N : ℕ) :
    paperSingularTerm h N =
      (1 / (Nat.totient (Nat.gcd h N) : ℝ)) *
        ((ArithmeticFunction.moebius (h / Nat.gcd h N) : ℝ) /
          (Nat.totient (h / Nat.gcd h N) : ℝ) ^ 2) := by
  have hh : 0 < h := Nat.pos_of_ne_zero hsf.ne_zero
  let d := Nat.gcd h N
  let k := h / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left N hh
  have hk : 0 < k := Nat.div_gcd_pos_of_pos_left N hh
  have hdk : d * k = h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h N)
  have hcop : d.Coprime k := Nat.coprime_of_squarefree_mul (by rwa [hdk])
  have hphi : Nat.totient h = Nat.totient d * Nat.totient k := by
    rw [← hdk, Nat.totient_mul hcop]
  have hphiD : (Nat.totient d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd).ne'
  have hphiK : (Nat.totient k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hk).ne'
  have hmu : ((ArithmeticFunction.moebius h : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
  unfold paperSingularTerm
  rw [paperRamanujan_squarefree hsf N]
  simp only [paperArcCoefficient, ← Complex.ofReal_natCast, ← Complex.ofReal_intCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  change (((ArithmeticFunction.moebius h : ℤ) : ℝ) / (Nat.totient h : ℝ)) ^ 2 *
      ((Nat.totient d : ℝ) * (ArithmeticFunction.moebius k : ℝ)) =
    (1 / (Nat.totient d : ℝ)) * ((ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ) ^ 2)
  rw [hphi, Nat.cast_mul, div_pow, hmu]
  field_simp

/-- Change a finite sum over multiples into its actual integer quotient range. -/
theorem paperSum_multiples_Icc {d : ℕ} (hd : 0 < d) (H : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ (Icc 1 H).filter (fun n => d ∣ n), f n) =
      ∑ k ∈ Icc 1 (H / d), f (d * k) := by
  symm
  apply sum_bij (fun k _ => d * k)
  · intro k hk
    have hk0 := mem_Icc.mp hk
    apply mem_filter.mpr
    constructor
    · apply mem_Icc.mpr
      constructor
      · nlinarith [hk0.1]
      · have hmul := (Nat.le_div_iff_mul_le hd).mp hk0.2
        nlinarith only [hmul]
    · exact dvd_mul_right d k
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro n hn
    have hn0 := mem_filter.mp hn
    obtain ⟨k, rfl⟩ := hn0.2
    refine ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · have hkpos : 0 < k := by nlinarith [(mem_Icc.mp hn0.1).1]
      exact hkpos
    · apply (Nat.le_div_iff_mul_le hd).mpr
      nlinarith [(mem_Icc.mp hn0.1).2]
  · intro k hk
    rfl

/-- One gcd fiber has exactly the coefficient used in the coprime Möbius sum. -/
theorem paperSingularTerm_mul_gcd {N d k : ℕ} (hN : 0 < N) (hd : 0 < d) (_hk : 0 < k)
    (hdN : d ∣ N) :
    (if Nat.gcd (d * k) N = d then paperSingularTerm (d * k) N else 0) =
      if Squarefree d then
        (1 / (Nat.totient d : ℝ)) *
          (if k.Coprime N then (ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ) ^ 2 else 0)
      else 0 := by
  by_cases hdSF : Squarefree d
  · rw [ite_eq_left hdSF]
    by_cases hkN : k.Coprime N
    · have hgcd : Nat.gcd (d * k) N = d := by
        rw [hkN.gcd_mul_right_cancel d, Nat.gcd_eq_left hdN]
      rw [ite_eq_left hgcd, ite_eq_left hkN]
      by_cases hkSF : Squarefree k
      · have hdkSF : Squarefree (d * k) :=
          (Nat.squarefree_mul (hkN.of_dvd_right hdN).symm).mpr ⟨hdSF, hkSF⟩
        rw [paperSingularTerm_squarefree hdkSF N, hgcd, Nat.mul_div_cancel_left k hd]
      · have hdkSF : ¬ Squarefree (d * k) := fun hs => hkSF hs.of_mul_right
        rw [paperSingularTerm_eq_zero_of_not_squarefree hdkSF,
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hkSF]
        simp
    · rw [ite_eq_right hkN, mul_zero]
      split_ifs with hgcd
      · apply paperSingularTerm_eq_zero_of_not_squarefree
        intro hsf
        have hc := Nat.coprime_div_gcd_of_squarefree hsf hN.ne'
        rw [hgcd, Nat.mul_div_cancel_left k hd] at hc
        exact hkN hc
      · rfl
  · rw [ite_eq_right hdSF]
    split_ifs
    · apply paperSingularTerm_eq_zero_of_not_squarefree
      exact fun hs => hdSF hs.of_mul_left
    · rfl

theorem paperSingular_gcd_fiber_eq_B {N d : ℕ} (hN : 0 < N) (hdN : d ∣ N) (H : ℕ) :
    (∑ h ∈ (Icc 1 H).filter (fun h => Nat.gcd h N = d), paperSingularTerm h N) =
      if Squarefree d then (1 / (Nat.totient d : ℝ)) * paperCoprimeMobiusPhiSum N (H / d) else 0 := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdN hN
  calc
    _ = ∑ h ∈ (Icc 1 H).filter (fun h => d ∣ h),
        if Nat.gcd h N = d then paperSingularTerm h N else 0 := by
      simp only [sum_filter]
      apply sum_congr rfl
      intro h hh
      by_cases hgcd : Nat.gcd h N = d
      · have hdh : d ∣ h := by rw [← hgcd]; exact Nat.gcd_dvd_left h N
        simp only [hgcd, hdh, ite_true]
      · simp only [hgcd, ite_false, ite_self]
    _ = ∑ k ∈ Icc 1 (H / d),
        if Nat.gcd (d * k) N = d then paperSingularTerm (d * k) N else 0 :=
      paperSum_multiples_Icc hd H _
    _ = ∑ k ∈ Icc 1 (H / d), if Squarefree d then
        (1 / (Nat.totient d : ℝ)) *
          (if k.Coprime N then (ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ) ^ 2 else 0)
        else 0 := by
      exact sum_congr rfl (fun k hk => paperSingularTerm_mul_gcd hN hd (mem_Icc.mp hk).1 hdN)
    _ = _ := by
      by_cases hsf : Squarefree d
      · simp only [hsf, ite_true]
        rw [paperCoprimeMobiusPhiSum, sum_filter, mul_sum]
      · simp only [hsf, ite_false, sum_const_zero]

theorem paperSingular_sum_decomposition {N : ℕ} (hN : 0 < N) (H : ℕ) :
    (∑ h ∈ Icc 1 H, paperSingularTerm h N) =
      ∑ d ∈ N.divisors.filter (fun d => Squarefree d ∧ d ≤ H),
        (1 / (Nat.totient d : ℝ)) * paperCoprimeMobiusPhiSum N (H / d) := by
  calc
    _ = ∑ d ∈ N.divisors, ∑ h ∈ (Icc 1 H).filter (fun h => Nat.gcd h N = d),
        paperSingularTerm h N := by
      symm
      exact sum_fiberwise_of_maps_to
        (fun h _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right h N, hN.ne'⟩) _
    _ = ∑ d ∈ N.divisors,
        if Squarefree d then (1 / (Nat.totient d : ℝ)) * paperCoprimeMobiusPhiSum N (H / d) else 0 := by
      exact sum_congr rfl (fun d hd => paperSingular_gcd_fiber_eq_B hN (Nat.dvd_of_mem_divisors hd) H)
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d hd
      by_cases hsf : Squarefree d
      · by_cases hdH : d ≤ H
        · simp only [hsf, hdH, and_self, ite_true]
        · have hcut : H / d = 0 := Nat.div_eq_of_lt (by omega)
          simp [hsf, hdH, hcut, paperCoprimeMobiusPhiSum]
      · simp [hsf]

/-- The original real-scale singular series has the paper's exact finite decomposition. -/
theorem paperSingularSeries_decomposition (X : ℝ) {N : ℕ} (hN : 0 < N) :
    paperSingularSeries X N =
      ∑ d ∈ N.divisors.filter (fun d => Squarefree d ∧ d ≤ ⌊X ^ (1 / 3 : ℝ)⌋₊),
        (1 / (Nat.totient d : ℝ)) *
          paperCoprimeMobiusPhiSum N (⌊X ^ (1 / 3 : ℝ)⌋₊ / d) := by
  rw [← paperSingular_sum_decomposition hN]
  unfold paperSingularSeries paperMajorDenominators paperSingularTerm paperRamanujanSum
  exact map_sum Complex.reAddGroupHom _ _

theorem paperDenominatorCutoff_ge_1200000 {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) : 1200000 ≤ ⌊X ^ (1 / 3 : ℝ)⌋₊ := by
  apply Nat.le_floor
  rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
  apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 1200000)
    (by linarith : 0 ≤ X) (by norm_num : (0 : ℝ) < 3)).mpr
  norm_num [Real.rpow_natCast]
  linarith

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperSingularTerm_mul_gcd
#print axioms GoldbachAudit.PaperA.paperSingularSeries_decomposition
#print axioms GoldbachAudit.PaperA.paperDenominatorCutoff_ge_1200000
