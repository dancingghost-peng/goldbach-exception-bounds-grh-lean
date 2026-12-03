import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Paper B, main theorem on the fixed-endpoint reflected budget.
The final theorem is conditional on the separately listed analytic inputs.
The finite arithmetic functions, modulus cutoff, centers and prime detector
in its statement are defined here. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachAudit.Reduction

def mu (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℤ)

def reflected (N n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n * mu (N - n)

def center (N : ℕ) : ℝ := ∑ n ∈ Finset.Ico 1 N, reflected N n

def discrepancy (N k : ℕ) : ℝ :=
  (∑ n ∈ (Finset.Ico 1 N).filter (fun n => n ≡ N [MOD k]), reflected N n) -
    center N / (Nat.totient k : ℝ)

def cutoff (C : ℝ) (N : ℕ) : ℕ :=
  ⌈Real.sqrt N * ((Real.log N) ^ C)⌉₊

def unitModuli (C : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (cutoff C N)).filter (fun k => k.Coprime N)

def signedRows (C : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ unitModuli C N, mu k * Real.log k * discrepancy N k

def absoluteBudget (C : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ unitModuli C N, mu k ^ 2 * Real.log k * |discrepancy N k|

def squarefreeMass (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 N, ArithmeticFunction.vonMangoldt n * mu (N - n) ^ 2

def singularSeries (N : ℕ) : ℝ :=
  2 * (∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / (((p.val : ℝ) - 1) ^ 2))) *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def squarefreeDensity (N : ℕ) : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p ∧ ¬p ∣ N},
    (1 - 1 / ((p.val : ℝ) * ((p.val : ℝ) - 1)))

def positiveBudget (N : ℕ) : ℝ :=
  (N : ℝ) * singularSeries N * (1 - squarefreeDensity N)

def primePowerPairMass (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ico 1 N).filter (fun n => (N-n).Prime),
    ArithmeticFunction.vonMangoldt n * Real.log (N-n : ℕ)

def primePairMass (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ico 1 N).filter (fun p => p.Prime ∧ (N-p).Prime),
    Real.log p * Real.log (N-p : ℕ)

def Represents (N : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N

def EventuallyEven (P : ℕ → Prop) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → P N

def AtBudget (C δ : ℝ) : Prop :=
  EventuallyEven (fun N => absoluteBudget C N ≤ (1-δ) * positiveBudget N)

def FMRB (C : ℝ) : Prop := ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ AtBudget C δ

theorem eventuallyBoth {P Q : ℕ → Prop} (hp : EventuallyEven P) (hq : EventuallyEven Q) :
    EventuallyEven (fun N => P N ∧ Q N) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact ⟨max a b, fun N hN he => ⟨ha N (le_trans (le_max_left _ _) hN) he,
      hb N (le_trans (le_max_right _ _) hN) he⟩⟩

theorem absMu (k : ℕ) : |mu k| = mu k ^ 2 := by
  have h : |ArithmeticFunction.moebius k| = ArithmeticFunction.moebius k ^ 2 := by
    rw [ArithmeticFunction.abs_moebius, ArithmeticFunction.moebius_sq]
  unfold mu
  exact_mod_cast h

theorem signedControlled (C : ℝ) (N : ℕ) : |signedRows C N| ≤ absoluteBudget C N := by
  unfold signedRows absoluteBudget
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro k _
  rw [abs_mul, abs_mul, absMu, abs_of_nonneg (Real.log_natCast_nonneg k)]

theorem center_le_squarefreeMass (N : ℕ) : center N ≤ squarefreeMass N := by
  unfold center squarefreeMass reflected
  apply Finset.sum_le_sum
  intro n _
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (absMu (N-n)))
    ArithmeticFunction.vonMangoldt_nonneg

theorem represents_of_positive {N : ℕ} (h : 0 < primePairMass N) : Represents N := by
  by_contra hn
  apply (ne_of_gt h)
  unfold primePairMass
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hpr, hprime, hprime'⟩ := Finset.mem_filter.mp hp
  have hpN := (Finset.mem_Ico.mp hpr).2
  exact (hn ⟨p, N-p, hprime, hprime', by omega⟩).elim

/-- The paper's unconditional estimates after fixing C sufficiently large.
The first line is the lower half of the signed identity (BV, GY and the
complementary triangular tail). The second is the squarefree-mass estimate.
The third removes proper prime powers. The last field records that the sum
of these explicit error scales is small relative to the positive budget.
These fields are hypotheses of the formal implication. -/
structure AnalyticInputs (C : ℝ) where
  cI : ℝ
  cQ : ℝ
  cP : ℝ
  estimates : EventuallyEven fun N =>
    0 ≤ singularSeries N ∧
    singularSeries N * ((N : ℝ) - center N) + signedRows C N -
        cI * N / (Real.log N) ^ 10 ≤ primePowerPairMass N ∧
    squarefreeMass N ≤ (N : ℝ) * squarefreeDensity N + cQ * N / (Real.log N) ^ 15 ∧
    primePowerPairMass N - cP * Real.sqrt N * (Real.log N) ^ 3 ≤ primePairMass N
  relativeError : ∀ η : ℝ, 0 < η → EventuallyEven fun N =>
    0 < positiveBudget N ∧
    cI * N / (Real.log N) ^ 10 + singularSeries N * (cQ * N / (Real.log N) ^ 15) +
       cP * Real.sqrt N * (Real.log N) ^ 3 ≤ η * positiveBudget N

theorem lowerBoundAt {C δ : ℝ} (data : AnalyticInputs C)
    (hδ : 0 < δ) (hH : AtBudget C δ) :
    EventuallyEven fun N => δ / 2 * positiveBudget N ≤ primePairMass N ∧
      0 < δ / 2 * positiveBudget N ∧ Represents N := by
  have hHalf : 0 < δ / 2 := by linarith
  obtain ⟨N₀, hh⟩ := eventuallyBoth (eventuallyBoth data.estimates (data.relativeError _ hHalf)) hH
  refine ⟨N₀, ?_⟩
  intro N hN he
  obtain ⟨⟨⟨hS, hIdentity, hMass, hPrimes⟩, hBudgetPos, hError⟩, hAbs⟩ := hh N hN he
  have hCenter := mul_le_mul_of_nonneg_left ((center_le_squarefreeMass N).trans hMass) hS
  have hPrimePower :
      positiveBudget N + signedRows C N -
        data.cI * N / (Real.log N) ^ 10 -
        singularSeries N * (data.cQ * N / (Real.log N) ^ 15) ≤ primePowerPairMass N := by
    unfold positiveBudget
    linarith only [hCenter, hIdentity]
  have hSigned : -absoluteBudget C N ≤ signedRows C N :=
    (abs_le.mp (signedControlled C N)).1
  have hLower : δ / 2 * positiveBudget N ≤ primePairMass N := by
    linarith only [hPrimePower, hSigned, hPrimes, hError, hAbs]
  have hPositive := mul_pos hHalf hBudgetPos
  exact ⟨hLower, hPositive, represents_of_positive (hPositive.trans_le hLower)⟩

/-- The fixed δ and C precede the sufficiently-large-even quantifier.
The uniform analytic theorem supplying the threshold C₀ is an explicit input. -/
theorem fmrImpliesGoldbach
    (analytic : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, Nonempty (AnalyticInputs C)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, FMRB C → EventuallyEven Represents := by
  obtain ⟨C₀, hp, hh⟩ := analytic
  refine ⟨C₀, hp, ?_⟩
  intro C hC hH
  obtain ⟨δ, hδ, _, hBudget⟩ := hH
  obtain ⟨data⟩ := hh C hC
  obtain ⟨N₀, h⟩ := lowerBoundAt data hδ hBudget
  exact ⟨N₀, fun N hN he => (h N hN he).2.2⟩

end GoldbachAudit.Reduction
