import PaperASingularDecomposition

/-!
Strict finite positive-term extraction from the actual singular series. The two
B estimates are explicit inputs of this transfer lemma; the analytic
arithmetic module supplies their constructions separately.
-/

noncomputable section

open Finset
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperSingular_strict_lower_from_B {N H : ℕ} (hN : 0 < N) (hEven : Even N)
    (hH : 1200000 ≤ H)
    (hBnonneg : ∀ T : ℕ, 1 ≤ T → 0 ≤ paperCoprimeMobiusPhiSum N T)
    (hBlower : ∀ T : ℕ, 600000 ≤ T → (13 / 20 : ℝ) < paperCoprimeMobiusPhiSum N T) :
    (13 / 10 : ℝ) < ∑ h ∈ Icc 1 H, paperSingularTerm h N := by
  let s : Finset ℕ := N.divisors.filter (fun d => Squarefree d ∧ d ≤ H)
  let f : ℕ → ℝ := fun d => (1 / (Nat.totient d : ℝ)) * paperCoprimeMobiusPhiSum N (H / d)
  have h1 : 1 ∈ s := by
    apply mem_filter.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨one_dvd N, hN.ne'⟩, squarefree_one, by omega⟩
  have h2 : 2 ∈ s := by
    apply mem_filter.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨even_iff_two_dvd.mp hEven, hN.ne'⟩,
      Nat.prime_two.squarefree, by omega⟩
  have hsubset : ({1, 2} : Finset ℕ) ⊆ s := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact h1
    · exact h2
  have hnonneg : ∀ d ∈ s, 0 ≤ f d := by
    intro d hd
    have hd0 := mem_filter.mp hd
    have hdpos := Nat.pos_of_mem_divisors hd0.1
    have hT : 1 ≤ H / d := Nat.div_pos hd0.2.2 hdpos
    exact mul_nonneg (by positivity) (hBnonneg _ hT)
  have hsum : f 1 + f 2 ≤ ∑ d ∈ s, f d := by
    have ht := sum_le_sum_of_subset_of_nonneg hsubset (fun d hd _ => hnonneg d hd)
    simpa using ht
  have hlow1 := hBlower H (by omega)
  have hlow2 := hBlower (H / 2) (by omega)
  have hsmall : paperCoprimeMobiusPhiSum N H + paperCoprimeMobiusPhiSum N (H / 2) ≤
      ∑ d ∈ s, f d := by simpa [f] using hsum
  rw [paperSingular_sum_decomposition hN]
  change (13 / 10 : ℝ) < ∑ d ∈ s, f d
  linarith

theorem paperSingularSeries_strict_lower_from_B {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    {N : ℕ} (hN : 0 < N) (hEven : Even N)
    (hBnonneg : ∀ T : ℕ, 1 ≤ T → 0 ≤ paperCoprimeMobiusPhiSum N T)
    (hBlower : ∀ T : ℕ, 600000 ≤ T → (13 / 20 : ℝ) < paperCoprimeMobiusPhiSum N T) :
    (13 / 10 : ℝ) < paperSingularSeries X N := by
  have h := paperSingular_strict_lower_from_B hN hEven (paperDenominatorCutoff_ge_1200000 hX)
    hBnonneg hBlower
  rw [paperSingularSeries_decomposition X hN]
  rw [paperSingular_sum_decomposition hN] at h
  exact h

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperSingularSeries_strict_lower_from_B

