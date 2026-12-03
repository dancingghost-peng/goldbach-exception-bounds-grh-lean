import GoldbachAudit.PaperAPrimePower
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! The actual prime-power cost of primes dividing the rational denominator. -/

noncomputable section

open Finset
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperPrimePowers (M : ℕ) : Finset ℕ := (range (M + 1)).filter IsPrimePow

theorem paperPrimePower_canonical_exponent {n : ℕ} (hn : IsPrimePow n) :
    ∃ j : ℕ, 1 ≤ j ∧ n.minFac ^ j = n := by
  obtain ⟨p, j, hp, hj, heq⟩ := (isPrimePow_nat_iff n).mp hn
  have hmin : n.minFac = p := by
    rw [← heq, Nat.pow_minFac hj.ne', hp.minFac_eq]
  exact ⟨j, hj, by simpa only [hmin] using heq⟩

theorem paperPrimePower_fiber_mass_le {M p : ℕ} (hM : 2 ≤ M) (hp : p.Prime) :
    (∑ n ∈ (paperPrimePowers M).filter (fun n => n.minFac = p),
      ArithmeticFunction.vonMangoldt n) ≤ Real.log (M : ℝ) := by
  have hM0 : M ≠ 0 := by omega
  have hsubset : (paperPrimePowers M).filter (fun n => n.minFac = p) ⊆
      (p ^ Nat.log p M).divisors := by
    intro n hn
    obtain ⟨hnPP, hbase⟩ := mem_filter.mp hn
    obtain ⟨hnrange, hnPow⟩ := mem_filter.mp hnPP
    have hnM : n ≤ M := Nat.le_of_lt_succ (mem_range.mp hnrange)
    obtain ⟨j, hj, heq⟩ := paperPrimePower_canonical_exponent hnPow
    rw [hbase] at heq
    have hjlog : j ≤ Nat.log p M := Nat.le_log_of_pow_le hp.one_lt (by simpa only [heq] using hnM)
    exact Nat.mem_divisors.mpr ⟨by rw [← heq]; exact pow_dvd_pow p hjlog, pow_ne_zero _ hp.ne_zero⟩
  calc
    _ ≤ ∑ n ∈ (p ^ Nat.log p M).divisors, ArithmeticFunction.vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((p ^ Nat.log p M : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ _ := by
      apply Real.log_le_log (by exact_mod_cast pow_pos hp.pos (Nat.log p M))
      exact_mod_cast Nat.pow_log_le_self p hM0

def paperNonunitPrimePowers (M h : ℕ) : Finset ℕ :=
  (range (M + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Coprime h)

theorem paperNonunitPrimePower_base_mem {M h n : ℕ} (hh : 0 < h)
    (hn : n ∈ paperNonunitPrimePowers M h) : n.minFac ∈ h.primeFactors := by
  obtain ⟨_, hnPow, hnCop⟩ := mem_filter.mp hn
  obtain ⟨p, j, hp, hj, heq⟩ := (isPrimePow_nat_iff n).mp hnPow
  have hmin : n.minFac = p := by rw [← heq, Nat.pow_minFac hj.ne', hp.minFac_eq]
  have hnot : ¬ p.Coprime h := by
    intro hc
    apply hnCop
    rw [← heq]
    exact hc.pow_left j
  have hpdvd : p ∣ h := by
    by_contra hpdvd
    exact hnot (hp.coprime_iff_not_dvd.mpr hpdvd)
  rw [hmin]
  exact hp.mem_primeFactors hpdvd hh.ne'

theorem paperNonunitPrimePower_mass_le {M h : ℕ} (hM : 2 ≤ M) (hh : 0 < h) :
    (∑ n ∈ paperNonunitPrimePowers M h, ArithmeticFunction.vonMangoldt n) ≤
      (h.primeFactors.card : ℝ) * Real.log (M : ℝ) := by
  have hmaps : ∀ n ∈ paperNonunitPrimePowers M h, n.minFac ∈ h.primeFactors :=
    fun _ hn => paperNonunitPrimePower_base_mem hh hn
  calc
    _ = ∑ p ∈ h.primeFactors, ∑ n ∈ (paperNonunitPrimePowers M h).filter (fun n => n.minFac = p),
        ArithmeticFunction.vonMangoldt n := (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _p ∈ h.primeFactors, Real.log (M : ℝ) := by
      apply sum_le_sum
      intro p hp
      apply (sum_le_sum_of_subset_of_nonneg
        (show (paperNonunitPrimePowers M h).filter (fun n => n.minFac = p) ⊆
            (paperPrimePowers M).filter (fun n => n.minFac = p) from by
          intro n hn
          obtain ⟨hnBad, hbase⟩ := mem_filter.mp hn
          obtain ⟨hnrange, hnPP, _⟩ := mem_filter.mp hnBad
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hnrange, hnPP⟩, hbase⟩)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
      exact paperPrimePower_fiber_mass_le hM (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]

theorem paperNonunitMangoldt_mass_le {M h : ℕ} (hM : 2 ≤ M) (hh : 0 < h) :
    (∑ n ∈ range (M + 1), if n.Coprime h then 0 else ArithmeticFunction.vonMangoldt n) ≤
      (h.primeFactors.card : ℝ) * Real.log (M : ℝ) := by
  have hEq : (∑ n ∈ range (M + 1), if n.Coprime h then 0 else ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ paperNonunitPrimePowers M h, ArithmeticFunction.vonMangoldt n := by
    rw [paperNonunitPrimePowers, sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hPP : IsPrimePow n
    · by_cases hCop : n.Coprime h <;> simp [hPP, hCop]
    · have hΛ : ArithmeticFunction.vonMangoldt n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hPP
      simp [hPP, hΛ]
  rw [hEq]
  exact paperNonunitPrimePower_mass_le hM hh

def paperNonunitCost (X : ℝ) (h : ℕ) : ℝ :=
  (h.primeFactors.card : ℝ) * Real.log (3 * X)

theorem paperNonunitCost_nonneg {X : ℝ} (hX : 1 ≤ X) (h : ℕ) : 0 ≤ paperNonunitCost X h := by
  unfold paperNonunitCost
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))

theorem paperNonunitMangoldtWeight_mass_le {X : ℝ} (hX : 1 ≤ X) {h : ℕ} (hh : 0 < h) :
    (∑ n ∈ range (⌊3 * X⌋₊ + 1), if n.Coprime h then 0 else mangoldtWeight X n) ≤
      paperNonunitCost X h := by
  have hM : 2 ≤ ⌊3 * X⌋₊ := by
    apply Nat.le_floor
    norm_num
    linarith
  calc
    _ ≤ ∑ n ∈ range (⌊3 * X⌋₊ + 1), if n.Coprime h then 0 else ArithmeticFunction.vonMangoldt n := by
      apply sum_le_sum
      intro n hn
      split_ifs
      · rfl
      · exact mangoldtWeight_le_vonMangoldt X n
    _ ≤ (h.primeFactors.card : ℝ) * Real.log (⌊3 * X⌋₊ : ℝ) := paperNonunitMangoldt_mass_le hM hh
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Real.log_le_log (by exact_mod_cast (show 0 < ⌊3 * X⌋₊ by omega))
        (Nat.floor_le (by linarith))

theorem paperNonunitWeightedSum_norm_le {X : ℝ} (hX : 1 ≤ X) {h : ℕ} (hh : 0 < h)
    (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) :
    ‖∑ n ∈ (range (⌊3 * X⌋₊ + 1)).filter (fun n => ¬ n.Coprime h),
      (mangoldtWeight X n : ℂ) * F n‖ ≤ paperNonunitCost X h := by
  calc
    _ ≤ ∑ n ∈ (range (⌊3 * X⌋₊ + 1)).filter (fun n => ¬ n.Coprime h),
        ‖(mangoldtWeight X n : ℂ) * F n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (range (⌊3 * X⌋₊ + 1)).filter (fun n => ¬ n.Coprime h), mangoldtWeight X n := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtWeight_nonneg X n)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hF n) (mangoldtWeight_nonneg X n)
    _ = ∑ n ∈ range (⌊3 * X⌋₊ + 1), if n.Coprime h then 0 else mangoldtWeight X n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      split_ifs <;> simp_all
    _ ≤ _ := paperNonunitMangoldtWeight_mass_le hX hh

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperNonunitWeightedSum_norm_le
