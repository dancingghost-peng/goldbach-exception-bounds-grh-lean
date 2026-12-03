import PaperALogSquareIntegral
import PaperADirichletKernelBounds
import Mathlib.MeasureTheory.Function.L2Space

/-!
The genuine conductor weight in the twisted Mellin Cauchy--Schwarz bound.
Young's inequality and the proved logarithmic-square integral give the
same 2.1 coefficient as the manuscript without an assumed L2 budget.
-/

noncomputable section

open MeasureTheory Set

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def mellinLogBudget (q : ℕ) (T : ℝ) : ℝ := 10 + Real.log ((q : ℝ) * (4 + T))

theorem mellinLogBudget_ge_ten {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 < T) :
    10 ≤ mellinLogBudget q T := by
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hArg : 1 ≤ (q : ℝ) * (4 + T) := by nlinarith
  unfold mellinLogBudget
  linarith [Real.log_nonneg hArg]

theorem paperUq_le_mellinLogBudget {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 < T) (t : ℝ) :
    PaperADirichletFoundation.paperUq q t ≤
      mellinLogBudget q T + Real.log (1 + |t / T|) := by
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hScale : |t / T| * T = |t| := by
    rw [abs_div, abs_of_pos hT]
    field_simp
  have hArg : 4 + |t| ≤ (4 + T) * (1 + |t / T|) := by
    nlinarith [abs_nonneg (t / T)]
  have hLog := Real.log_le_log (mul_pos hq (by positivity : 0 < 4 + |t|))
    (mul_le_mul_of_nonneg_left hArg hq.le)
  rw [← mul_assoc, Real.log_mul (by positivity : (q : ℝ) * (4 + T) ≠ 0)
    (by positivity : (1 + |t / T| : ℝ) ≠ 0)] at hLog
  unfold PaperADirichletFoundation.paperUq mellinLogBudget
  linarith

def mellinCauchyMajorant (q : ℕ) (T t : ℝ) : ℝ :=
  (6 / 5 : ℝ) * mellinLogBudget q T ^ 2 * (1 + (t / T) ^ 2)⁻¹ +
    6 * (Real.log (1 + |t / T|) ^ 2 / (1 + (t / T) ^ 2))

theorem mellinCauchyWeight_pointwise {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 < T) (t : ℝ) :
    PaperADirichletFoundation.paperUq q t ^ 2 / (1 + (t / T) ^ 2) ≤
      mellinCauchyMajorant q T t := by
  let b := mellinLogBudget q T
  let l := Real.log (1 + |t / T|)
  have hb : 0 ≤ b := by dsimp [b]; linarith [mellinLogBudget_ge_ten (q := q) hT]
  have hl : 0 ≤ l := Real.log_nonneg (by linarith [abs_nonneg (t / T)])
  have hu : 0 ≤ PaperADirichletFoundation.paperUq q t := by
    linarith [PaperADirichletFoundation.paperUq_ge_ten q t]
  have hU := paperUq_le_mellinLogBudget (q := q) hT t
  have hSq : PaperADirichletFoundation.paperUq q t ^ 2 ≤ (6 / 5 : ℝ) * b ^ 2 + 6 * l ^ 2 := by
    have hBound : PaperADirichletFoundation.paperUq q t ≤ b + l := hU
    have h := (sq_le_sq₀ hu (add_nonneg hb hl)).2 hBound
    nlinarith [sq_nonneg (b - 5 * l)]
  have hDen : 0 < 1 + (t / T) ^ 2 := by positivity
  calc
    _ ≤ ((6 / 5 : ℝ) * b ^ 2 + 6 * l ^ 2) / (1 + (t / T) ^ 2) :=
      div_le_div_of_nonneg_right hSq hDen.le
    _ = _ := by unfold mellinCauchyMajorant; dsimp [b, l]; ring

theorem mellinCauchyMajorant_integrable (q : ℕ) {T : ℝ} (hT : 0 < T) :
    Integrable (mellinCauchyMajorant q T) :=
  ((integrable_inv_one_add_sq.comp_div hT.ne').const_mul ((6 / 5 : ℝ) * mellinLogBudget q T ^ 2)).add
    ((logSquare_integrable.comp_div hT.ne').const_mul 6)

theorem mellinCauchyWeight_integrable {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => PaperADirichletFoundation.paperUq q t ^ 2 / (1 + (t / T) ^ 2)) := by
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hContinuous : Continuous (fun t : ℝ =>
      PaperADirichletFoundation.paperUq q t ^ 2 / (1 + (t / T) ^ 2)) := by
    apply Continuous.div
    · apply Continuous.pow
      apply Continuous.const_add
      exact (continuous_const.mul (continuous_const.add continuous_abs)).log
        (fun t => ne_of_gt (mul_pos hq (by change 0 < 4 + |t|; linarith [abs_nonneg t])))
    · fun_prop
    · intro t
      positivity
  apply (mellinCauchyMajorant_integrable q hT).mono' hContinuous.aestronglyMeasurable
  filter_upwards with t
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ PaperADirichletFoundation.paperUq q t ^ 2 / (1 + (t / T) ^ 2))] using
    mellinCauchyWeight_pointwise (q := q) hT t

/-- Squaring 2.1 gives 441/100, the original first Cauchy-factor budget. -/
theorem mellinCauchyWeight_integral_le {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, PaperADirichletFoundation.paperUq q t ^ 2 / (1 + (t / T) ^ 2)) ≤
      (441 / 100 : ℝ) * T * mellinLogBudget q T ^ 2 := by
  have hMajorant := integral_mono (mellinCauchyWeight_integrable (q := q) hT)
    (mellinCauchyMajorant_integrable q hT) (mellinCauchyWeight_pointwise (q := q) hT)
  have hIntegral : (∫ t : ℝ, mellinCauchyMajorant q T t) =
      T * ((6 / 5 : ℝ) * mellinLogBudget q T ^ 2 * Real.pi +
        6 * (∫ v : ℝ, Real.log (1 + |v|) ^ 2 / (1 + v ^ 2))) := by
    unfold mellinCauchyMajorant
    rw [integral_add
      ((integrable_inv_one_add_sq.comp_div hT.ne').const_mul _)
      ((logSquare_integrable.comp_div hT.ne').const_mul 6),
      integral_const_mul, integral_const_mul]
    change (6 / 5 : ℝ) * mellinLogBudget q T ^ 2 *
        (∫ a : ℝ, (fun v : ℝ => (1 + v ^ 2)⁻¹) (a / T)) +
        6 * (∫ a : ℝ, (fun v : ℝ => Real.log (1 + |v|) ^ 2 / (1 + v ^ 2)) (a / T)) = _
    rw [Measure.integral_comp_div (fun v : ℝ => (1 + v ^ 2)⁻¹) T,
      Measure.integral_comp_div (fun v : ℝ => Real.log (1 + |v|) ^ 2 / (1 + v ^ 2)) T,
      integral_univ_inv_one_add_sq]
    simp only [smul_eq_mul, abs_of_pos hT]
    ring
  rw [hIntegral] at hMajorant
  have hBase := mellinLogBudget_ge_ten (q := q) hT
  have hSquare : 100 ≤ mellinLogBudget q T ^ 2 := by nlinarith
  have hNumeric : (6 / 5 : ℝ) * mellinLogBudget q T ^ 2 * Real.pi +
      6 * (∫ v : ℝ, Real.log (1 + |v|) ^ 2 / (1 + v ^ 2)) ≤
        (441 / 100 : ℝ) * mellinLogBudget q T ^ 2 := by
    have hPi := mul_le_mul_of_nonneg_left Real.pi_lt_d2.le
      (show 0 ≤ (6 / 5 : ℝ) * mellinLogBudget q T ^ 2 by positivity)
    nlinarith [logSquare_integral_lt_nine]
  exact hMajorant.trans (by nlinarith [mul_le_mul_of_nonneg_left hNumeric hT.le])

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.mellinCauchyWeight_integral_le
#print axioms GoldbachAudit.PaperA.mellinCauchyWeight_integral_le
