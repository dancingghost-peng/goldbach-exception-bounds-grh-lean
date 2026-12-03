import PaperASquaredMellinInversion
import PaperADirichletEulerBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The weighted Perron identity for the actual squared Paper A weight, at
every positive real X.  The summation/integration interchange is justified
by an actual summable integral-norm majorant on Re s = 2.
-/

noncomputable section

open Complex MeasureTheory ArithmeticFunction
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def squaredPerronTerm (X : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (fun n => (Λ n : ℂ)) ((2 : ℂ) + (t : ℂ) * I) n *
    (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
      paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)

theorem squaredPerronTerm_norm {X : ℝ} (hX : 0 < X) (n : ℕ) (t : ℝ) :
    ‖squaredPerronTerm X n t‖ =
      ‖LSeries.term (fun n => (Λ n : ℂ)) (2 : ℂ) n‖ * X ^ 2 *
        ‖paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)‖ := by
  have hN : ‖LSeries.term (fun n => (Λ n : ℂ)) ((2 : ℂ) + (t : ℂ) * I) n‖ =
      ‖LSeries.term (fun n => (Λ n : ℂ)) (2 : ℂ) n‖ := by
    simp only [LSeries.norm_term_eq]
    norm_num
  have hPow : ‖(X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)‖ = X ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
    norm_num
  simp only [squaredPerronTerm, norm_mul, hN, hPow]

theorem squaredPerronTerm_continuous {X : ℝ} (hX : 0 < X) (n : ℕ) :
    Continuous (squaredPerronTerm X n) := by
  by_cases hn : n = 0
  · subst n
    change Continuous (fun t : ℝ => squaredPerronTerm X 0 t)
    simp only [squaredPerronTerm, LSeries.term_zero, zero_mul]
    exact continuous_const
  have hLine : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) := by fun_prop
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hPowN := (continuous_const_cpow' hN).comp hLine
  have hPowX := (continuous_const_cpow' hXne).comp hLine
  have hTerm : Continuous (fun t : ℝ =>
      LSeries.term (fun n => (Λ n : ℂ)) ((2 : ℂ) + (t : ℂ) * I) n) := by
    simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div hPowN (fun t => Complex.cpow_ne_zero_iff.mpr (.inl hN))
  exact (hTerm.mul hPowX).mul paperSquaredMellin_rightLine_continuous

theorem squaredPerronTerm_integrable {X : ℝ} (hX : 0 < X) (n : ℕ) :
    Integrable (squaredPerronTerm X n) := by
  apply (((paperSquaredMellin_verticalIntegrable_two).norm.const_mul
    (‖LSeries.term (fun n => (Λ n : ℂ)) (2 : ℂ) n‖ * X ^ 2))).mono'
      (squaredPerronTerm_continuous hX n).aestronglyMeasurable
  filter_upwards with t
  rw [squaredPerronTerm_norm hX]
  rfl

theorem squaredPerronTerm_integral_norm_summable {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ => ∫ t : ℝ, ‖squaredPerronTerm X n t‖) := by
  have hSeries : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n => (Λ n : ℂ)) (2 : ℂ) n‖) :=
    (LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm
  have hIntegral (n : ℕ) : (∫ t : ℝ, ‖squaredPerronTerm X n t‖) =
      ‖LSeries.term (fun n => (Λ n : ℂ)) (2 : ℂ) n‖ *
        (X ^ 2 * (∫ t : ℝ, ‖paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)‖)) := by
    simp_rw [squaredPerronTerm_norm hX]
    rw [integral_const_mul]
    ring
  simpa only [hIntegral] using hSeries.mul_right
    (X ^ 2 * (∫ t : ℝ, ‖paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)‖))

theorem squaredPerronTerm_integral {X : ℝ} (hX : 0 < X) (n : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, squaredPerronTerm X n t) =
      (Λ n : ℂ) * paperSquaredWeight ((n : ℝ) / X) := by
  by_cases hn : n = 0
  · subst n
    simp [squaredPerronTerm]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hArgument : 0 < (n : ℝ) / X := div_pos hnR hX
  have hPowers (s : ℂ) : (n : ℂ) ^ (-s) * (X : ℂ) ^ s =
      (((n : ℝ) / X : ℝ) : ℂ) ^ (-s) := by
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hnR.le hX.le]
    simp only [Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv, inv_inv]
  have hPointwise (t : ℝ) : squaredPerronTerm X n t = (Λ n : ℂ) *
      ((((n : ℝ) / X : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
        paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)) := by
    rw [squaredPerronTerm, LSeries.term_of_ne_zero hn, div_eq_mul_inv,
      ← Complex.cpow_neg]
    rw [mul_assoc (Λ n : ℂ), hPowers]
    ring
  have hInverse := paperSquaredWeight_mellin_inversion hArgument
  change (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
    ((((n : ℝ) / X : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))) *
      paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)) =
        paperSquaredWeight ((n : ℝ) / X) at hInverse
  calc
    _ = (Λ n : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        ((((n : ℝ) / X : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))) *
          paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)) := by
      simp_rw [hPointwise]
      rw [integral_const_mul]
      push_cast
      ring
    _ = _ := by rw [hInverse]

/-- The actual weighted Perron identity, including absolute integral-norm
summability for its interchange. No GRH or explicit-formula input is used. -/
theorem paperSquaredWeight_perron {X : ℝ} (hX : 0 < X) :
    HasSum (fun n : ℕ => (Λ n : ℂ) * paperSquaredWeight ((n : ℝ) / X))
      ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
          (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
            paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)) := by
  have h := (hasSum_integral_of_summable_integral_norm
    (squaredPerronTerm_integrable hX) (squaredPerronTerm_integral_norm_summable hX)).mul_left
      (1 / (2 * Real.pi) : ℂ)
  have hSum (t : ℝ) : (∑' n : ℕ, squaredPerronTerm X n t) =
      (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
        (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I) := by
    simp only [squaredPerronTerm, tsum_mul_right]
    change LSeries (fun n => (Λ n : ℂ)) _ * _ * _ = _
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by norm_num)]
    simp only [logDeriv, Pi.div_apply, neg_div]
  simpa only [squaredPerronTerm_integral hX, hSum] using h

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperSquaredWeight_perron
#print axioms GoldbachAudit.PaperA.paperSquaredWeight_perron
