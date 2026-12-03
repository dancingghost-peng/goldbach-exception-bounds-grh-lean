import GoldbachAudit.Reduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Order

set_option autoImplicit false

/-!
Paper A, counting argument for the dyadic exception theorem in `exceptions.tex`.
The final theorem uses the manuscript's exceptional integers in the half-open
window, with the Fourier amplitude and full energy as analytic hypotheses.
-/

namespace GoldbachAudit.PaperA

open scoped BigOperators

/-- Substituting the two energy estimates on the major and minor arcs. -/
theorem energyCoefficient :
    (1945 : ℚ) * (89 / 40) + (1945 * 15) / (1945 - 15) * (211 / 100)
      = 16827751 / 3860 := by
  norm_num

/-- The rounded sum of the arc-tail and prime-power losses at width 100. -/
theorem tailAndPowerLoss :
    25 * (68 / 25 : ℚ) * 100 ^ 3 / (6 * (157 / 50) ^ 4 * 1414000000) +
      2 * (283 / 200 : ℚ) * 43 ^ 2 / 1414000000 < 87 / 1000000 := by
  norm_num

/-- The amplitude left for an exceptional even integer. -/
theorem amplitudeCoefficient :
    (3 / 4 : ℚ) * (13 / 10) - 87 / 1000000 = 974913 / 1000000 := by
  norm_num

/-- Final factor multiplying the square-root and logarithmic scale. -/
theorem exceptionCoefficient :
    (16827751 / 3860 : ℚ) / (974913 / 1000000) ^ 2
      = 841387550000000000 / 183437884010817 := by
  norm_num

/-- The quadratic optimization in the residual energy estimate.
In the paper, `u` and `v` are the square roots of the two major-arc energies. -/
theorem residualEnergyBound (s u v : ℝ) (hs : s ≤ 89 / 40)
    (hv : v ^ 2 ≤ 211 / 100) :
    1945 * (s - u ^ 2) + 15 * (u + v) ^ 2 ≤ 16827751 / 3860 := by
  nlinarith only [hs, hv, sq_nonneg (1930 * u - 15 * v)]

/-- The last counting step, including the integer floor. The energy is
written with the positive factor `X ^ 2` exposed on both sides. -/
theorem exceptionalCountFromEnergy {ι : Type*} (exceptional : Finset ι)
    (residual : ι → ℝ) (X : ℝ) (hX : 0 < X)
    (hAmp : ∀ n ∈ exceptional, (974913 / 1000000 : ℝ) * X ≤ |residual n|)
    (hEnergy : ∑ n ∈ exceptional, residual n ^ 2 ≤
      (16827751 / 3860 : ℝ) * (Real.sqrt X * Real.log X ^ 3) * X ^ 2) :
    (exceptional.card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ := by
  have hScaled :
      ((exceptional.card : ℝ) * (974913 / 1000000 : ℝ) ^ 2) * X ^ 2 ≤
      (16827751 / 3860 : ℝ) * (Real.sqrt X * Real.log X ^ 3) * X ^ 2 := by
    calc
      _ = ∑ _n ∈ exceptional, ((974913 / 1000000 : ℝ) * X) ^ 2 := by
        simp [mul_pow, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ n ∈ exceptional, residual n ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        calc
          _ ≤ |residual n| ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hAmp n hn) 2
          _ = _ := sq_abs _
      _ ≤ _ := hEnergy
  have hCount := le_of_mul_le_mul_right hScaled (sq_pos_of_pos hX)
  apply Int.le_floor.mpr
  push_cast
  linarith only [hCount]

/-- Even integers in (X,2X] without a representation by two primes.
The predicate `Represents` allows equal primes. -/
noncomputable def dyadicExceptions (X : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
    (fun n => Even n ∧ ¬ GoldbachAudit.Reduction.Represents n)

theorem mem_dyadicExceptions {X : ℝ} (hX : 0 ≤ X) (n : ℕ) :
    n ∈ dyadicExceptions X ↔
      X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X ∧ Even n ∧ ¬ GoldbachAudit.Reduction.Represents n := by
  classical
  simp [dyadicExceptions, Nat.floor_lt hX, Nat.le_floor_iff (show 0 ≤ 2 * X by positivity),
    and_assoc]

/-- Count the actual exceptions from the signed Fourier lower bound on
`-residual` at each exception and the summable energy over all of ℤ. -/
theorem dyadicCountFromFourierBounds {X : ℝ} (hX : 0 < X) (residual : ℤ → ℝ)
    (hAmp : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
      ¬ GoldbachAudit.Reduction.Represents n →
      (974913 / 1000000 : ℝ) * X ≤ -residual n)
    (hSummable : Summable fun n : ℤ => residual n ^ 2)
    (hEnergy : ∑' n : ℤ, residual n ^ 2 ≤
      (16827751 / 3860 : ℝ) * (Real.sqrt X * Real.log X ^ 3) * X ^ 2) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ := by
  classical
  apply exceptionalCountFromEnergy (dyadicExceptions X) (fun n => residual n) X hX
  · intro n hn
    obtain ⟨hl, hr, he, hrep⟩ := (mem_dyadicExceptions hX.le n).mp hn
    exact (hAmp n hl hr he hrep).trans (neg_le_abs _)
  · let indices := (dyadicExceptions X).image (fun n : ℕ => (n : ℤ))
    have hImage : ∑ i ∈ indices, residual i ^ 2 =
        ∑ n ∈ dyadicExceptions X, residual n ^ 2 :=
      Finset.sum_image (fun _ _ _ _ h => Int.ofNat.inj h)
    rw [← hImage]
    exact (hSummable.sum_le_tsum indices (fun n _ => sq_nonneg (residual n))).trans hEnergy

end GoldbachAudit.PaperA
