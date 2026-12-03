import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries

/-!
The genuine Euler-series logarithmic derivative on Re s = 2 is bounded
by two, uniformly over characters and heights. No GRH is used.
-/

noncomputable section

open Complex Real MeasureTheory Set
open scoped ArithmeticFunction LSeries.notation

set_option autoImplicit false

namespace PaperADirichletFoundation

theorem real_log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hSqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h := Real.log_le_sub_one_of_pos (div_pos hSqrt (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hSqrt.ne' (by norm_num), Real.log_sqrt hx.le] at h
  have hTwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- A direct integral test, with the terms at zero and one omitted. -/
theorem tail_threeHalves_hasSum_and_le_two :
    ∃ A : ℝ, HasSum (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) A ∧ A ≤ 2 := by
  have hSummable : Summable (fun n : ℕ => (n : ℝ) ^ (-3 / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hTail : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) :=
    (summable_nat_add_iff 2).2 hSummable
  refine ⟨_, hTail.hasSum, ?_⟩
  have hAnti : AntitoneOn (fun x : ℝ => x ^ (-3 / 2 : ℝ)) (Ici 1) := by
    intro x hx y hy hxy
    have hxOne : (1 : ℝ) ≤ x := hx
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by norm_num)
  have hAntiCast : AntitoneOn (fun x : ℝ => x ^ (-3 / 2 : ℝ))
      (Ici ((1 : ℕ) : ℝ)) := by simpa only [Nat.cast_one] using hAnti
  have hNonneg : ∀ x ∈ Ioi ((1 : ℕ) : ℝ), 0 ≤ x ^ (-3 / 2 : ℝ) := by
    intro x hx
    have hxOne : (1 : ℝ) < x := by simpa using hx
    exact Real.rpow_nonneg (by linarith) _
  have hIntegral := AntitoneOn.tsum_comp_add_le_integral 1 hAntiCast
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num))
    hNonneg
  have hValue : (∫ x : ℝ in Ioi 1, x ^ (-3 / 2 : ℝ)) = 2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num)]
    norm_num
  simpa only [Nat.add_assoc, Nat.reduceAdd, Nat.cast_one, hValue] using hIntegral

/-- Exact identification with the Euler series in its convergent half-plane. -/
theorem LFunction_logDeriv_eq_neg_twist_vonMangoldt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (DirichletCharacter.LFunction χ) s = -LSeries (↗χ * ↗Λ) s := by
  rw [logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
  simp only [neg_div, neg_neg]

theorem norm_twist_vonMangoldt_term_le_threeHalves {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖LSeries.term (↗χ * ↗Λ) s n‖ ≤ (n : ℝ) ^ (-3 / 2 : ℝ) := by
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnZero : n ≠ 0 := by omega
  have hCoeff : ‖(↗χ * ↗Λ) n‖ ≤ Real.sqrt (n : ℝ) := by
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
    calc
      ‖χ n‖ * Λ n ≤ 1 * Λ n :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one n) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ Real.log (n : ℝ) := by simpa using (ArithmeticFunction.vonMangoldt_le_log (n := n))
      _ ≤ Real.sqrt (n : ℝ) := real_log_le_sqrt hnPos
  rw [LSeries.norm_term_eq, ite_eq_right hnZero, hs]
  calc
    _ ≤ Real.sqrt (n : ℝ) / (n : ℝ) ^ (2 : ℝ) :=
      div_le_div_of_nonneg_right hCoeff (Real.rpow_nonneg hnPos.le _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hnPos]
      norm_num

/-- Uniform absolute Euler bound for the actual Dirichlet L-function.
The modulus and the character are unrestricted, and GRH is not assumed. -/
theorem norm_LFunction_logDeriv_le_two {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2) :
    ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ 2 := by
  have hsRight : 1 < s.re := by linarith
  have hFull : HasSum (LSeries.term (↗χ * ↗Λ) s) (LSeries (↗χ * ↗Λ) s) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hsRight).LSeriesHasSum
  have hTail : HasSum (fun n : ℕ => LSeries.term (↗χ * ↗Λ) s (n + 2))
      (LSeries (↗χ * ↗Λ) s) := by
    have h := (hasSum_nat_add_iff' 2).2 hFull
    simpa [Finset.sum_range_succ, LSeries.term] using h
  obtain ⟨A, hA, hBound⟩ := tail_threeHalves_hasSum_and_le_two
  have hNorm : ‖LSeries (↗χ * ↗Λ) s‖ ≤ A :=
    hTail.norm_le_of_bounded hA
      (fun n => norm_twist_vonMangoldt_term_le_threeHalves χ hs (by omega))
  rw [LFunction_logDeriv_eq_neg_twist_vonMangoldt χ hsRight, norm_neg]
  exact hNorm.trans hBound

end PaperADirichletFoundation

#check PaperADirichletFoundation.norm_LFunction_logDeriv_le_two
#print axioms PaperADirichletFoundation.norm_LFunction_logDeriv_le_two
