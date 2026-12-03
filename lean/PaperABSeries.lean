import PaperAFiniteEuler
import PaperASingularDefinitions

/-! Genuine coprime Moebius/totient coefficients for the singular series. -/

noncomputable section

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius zeta

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperCoprimeRestriction (N : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime N then f n else 0, by simp⟩

theorem paperCoprimeRestriction_multiplicative (N : ℕ) (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) : (paperCoprimeRestriction N f).IsMultiplicative := by
  constructor
  · simpa [paperCoprimeRestriction] using hf.1
  · intro m n hmn
    change (if (m * n).Coprime N then f (m * n) else 0) =
      (if m.Coprime N then f m else 0) * (if n.Coprime N then f n else 0)
    by_cases hm : m.Coprime N
    · by_cases hn : n.Coprime N
      · rw [ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩), ite_eq_left hm, ite_eq_left hn]
        exact hf.map_mul_of_coprime hmn
      · have hProd : ¬(m * n).Coprime N := fun h => hn (Nat.coprime_mul_iff_left.mp h).2
        rw [ite_eq_right hProd, ite_eq_right hn, mul_zero]
    · have hProd : ¬(m * n).Coprime N := fun h => hm (Nat.coprime_mul_iff_left.mp h).1
      rw [ite_eq_right hProd, ite_eq_right hm, zero_mul]

def paperCoprimeSignedAF (N : ℕ) : ArithmeticFunction ℝ :=
  paperCoprimeRestriction N
    ((μ : ArithmeticFunction ℝ).pdiv (paperTotientAF.ppow 2))

def paperCoprimeAbsoluteAF (N : ℕ) : ArithmeticFunction ℝ :=
  paperCoprimeRestriction N
    (((μ : ArithmeticFunction ℝ).ppow 2).pdiv (paperTotientAF.ppow 2))

theorem paperCoprimeSignedAF_multiplicative (N : ℕ) :
    (paperCoprimeSignedAF N).IsMultiplicative :=
  paperCoprimeRestriction_multiplicative N _
    (ArithmeticFunction.isMultiplicative_moebius.intCast.pdiv
      paperTotientAF_multiplicative.ppow)

theorem paperCoprimeAbsoluteAF_multiplicative (N : ℕ) :
    (paperCoprimeAbsoluteAF N).IsMultiplicative :=
  paperCoprimeRestriction_multiplicative N _
    (ArithmeticFunction.isMultiplicative_moebius.intCast.ppow.pdiv
      paperTotientAF_multiplicative.ppow)

theorem paperCoprimeSignedAF_apply (N n : ℕ) :
    paperCoprimeSignedAF N n =
      if n.Coprime N then (μ n : ℝ) / (n.totient : ℝ) ^ 2 else 0 := by
  unfold paperCoprimeSignedAF paperCoprimeRestriction
  simp only [ArithmeticFunction.coe_mk, ArithmeticFunction.pdiv_apply,
    ArithmeticFunction.ppow_apply (by norm_num : 0 < 2), ArithmeticFunction.intCoe_apply]
  rfl

theorem paperCoprimeAbsoluteAF_apply (N n : ℕ) :
    paperCoprimeAbsoluteAF N n =
      if n.Coprime N then (μ n : ℝ) ^ 2 / (n.totient : ℝ) ^ 2 else 0 := by
  unfold paperCoprimeAbsoluteAF paperCoprimeRestriction
  simp only [ArithmeticFunction.coe_mk, ArithmeticFunction.pdiv_apply,
    ArithmeticFunction.ppow_apply (by norm_num : 0 < 2), ArithmeticFunction.intCoe_apply]
  rfl

theorem paper_moebius_abs_eq_sq (n : ℕ) : |(μ n : ℝ)| = (μ n : ℝ) ^ 2 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> rw [h] <;> norm_num

theorem paperCoprimeSignedAF_abs (N n : ℕ) :
    |paperCoprimeSignedAF N n| = paperCoprimeAbsoluteAF N n := by
  rw [paperCoprimeSignedAF_apply, paperCoprimeAbsoluteAF_apply]
  split_ifs
  · rw [abs_div, paper_moebius_abs_eq_sq, abs_of_nonneg (sq_nonneg (n.totient : ℝ))]
  · simp

theorem paperCoprimeAbsoluteAF_nonneg (N n : ℕ) : 0 ≤ paperCoprimeAbsoluteAF N n := by
  rw [← paperCoprimeSignedAF_abs]
  exact abs_nonneg _

theorem paperCoprimeAbsoluteAF_of_not_squarefree (N n : ℕ) (hn : ¬Squarefree n) :
    paperCoprimeAbsoluteAF N n = 0 := by
  simp [paperCoprimeAbsoluteAF_apply, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]

theorem paperCoprimeSignedAF_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    paperCoprimeSignedAF N p =
      if p ∣ N then 0 else -(1 / ((p : ℝ) - 1) ^ 2) := by
  by_cases hpN : p ∣ N <;>
    simp [paperCoprimeSignedAF_apply, hp.coprime_iff_not_dvd, hpN,
      ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le, neg_div]

theorem paperCoprimeAbsoluteAF_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    paperCoprimeAbsoluteAF N p =
      if p ∣ N then 0 else 1 / ((p : ℝ) - 1) ^ 2 := by
  by_cases hpN : p ∣ N <;>
    simp [paperCoprimeAbsoluteAF_apply, hp.coprime_iff_not_dvd, hpN,
      ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le]

theorem paperCoprimeMobiusPhiSum_eq_signed_prefix (N T : ℕ) :
    paperCoprimeMobiusPhiSum N T = ∑ k ∈ Icc 1 T, paperCoprimeSignedAF N k := by
  rw [paperCoprimeMobiusPhiSum, sum_filter]
  exact sum_congr rfl (fun k hk => (paperCoprimeSignedAF_apply N k).symm)

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperCoprimeSignedAF_abs
#print axioms GoldbachAudit.PaperA.paperCoprimeMobiusPhiSum_eq_signed_prefix
