import PaperASquaredMellin
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
The actual squared Paper A weight agrees with Mathlib's Mellin transform.
Its right-line transform is integrable, so Mellin inversion is proved for
every positive real argument, with no inversion hypothesis left over.
-/

noncomputable section

open Complex MeasureTheory Set

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperSquaredWeight (u : ℝ) : ℂ := (paperWeight u : ℂ) ^ 2

theorem paperSquaredWeight_continuous : Continuous paperSquaredWeight :=
  (Complex.continuous_ofReal.comp paperWeight_continuous).pow 2

theorem paperSquaredMellin_mellinConvergent {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent paperSquaredWeight s := by
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) * paperSquaredWeight u
  have hsmall : IntegrableOn f (Ioo 0 3) := by
    simpa only [f, paperSquaredWeight, mul_comm] using paperSquaredMellin_integrableOn hs
  have hIndicator := hsmall.integrable_indicator measurableSet_Ioo
  change IntegrableOn f (Ioi 0)
  apply hIndicator.integrableOn.congr_fun _ measurableSet_Ioi
  intro u hu
  by_cases h3 : u < 3
  · simp [indicator_of_mem (show u ∈ Ioo (0 : ℝ) 3 from ⟨hu, h3⟩)]
  · have hz : f u = 0 := by
      dsimp [f, paperSquaredWeight]
      rw [paperWeight_zero_right (le_of_not_gt h3)]
      simp
    simp [indicator_of_notMem (show u ∉ Ioo (0 : ℝ) 3 from fun h => h3 h.2), hz]

theorem paperSquaredMellin_eq_mellin (s : ℂ) :
    paperSquaredMellin s = mellin paperSquaredWeight s := by
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) * paperSquaredWeight u
  have hSmall : (∫ u in Ioo (0 : ℝ) 3, f u) = paperSquaredMellin s := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u _
    simp only [f, paperSquaredWeight, mul_comm]
  rw [← hSmall]
  change (∫ u in Ioo (0 : ℝ) 3, f u) = ∫ u in Ioi (0 : ℝ), f u
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with u
  by_cases h0 : 0 < u
  · by_cases h3 : u < 3
    · simp [h0, h3]
    · have hz : f u = 0 := by
        dsimp [f, paperSquaredWeight]
        rw [paperWeight_zero_right (le_of_not_gt h3)]
        simp
      simp [h0, h3, hz]
  · simp [h0]

theorem norm_squaredMellinNumerator_rightLine_le (t : ℝ) :
    ‖paperSquaredMellinNumerator ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 73 := by
  let s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hRise := norm_squaredMellin_rising_density_le_one (s := s) (by dsimp [s]; norm_num)
  have hFirst := norm_squaredMellin_first_atom_le_two (s := s) (by dsimp [s]; norm_num)
  have hFall : ‖(2 : ℂ) * (∫ u in (2 : ℝ)..3, (u : ℂ) ^ (s + 1))‖ ≤ 54 := by
    have hInt : ‖∫ u in (2 : ℝ)..3, (u : ℂ) ^ (s + 1)‖ ≤ 27 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (2 : ℝ)) (b := (3 : ℝ)) (C := (27 : ℝ))
        (f := fun u : ℝ => (u : ℂ) ^ (s + 1)) (fun u hu => ?_)
      · norm_num at h
        exact h
      · rw [uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        have hExp : (s + 1).re = 3 := by dsimp [s]; norm_num
        rw [hExp, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc
          u ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ hu0.le hu.2 3
          _ = 27 := by norm_num
    rw [norm_mul]
    norm_num
    linarith
  have hSecond : ‖(2 : ℂ) * (2 : ℂ) ^ (s + 1)‖ ≤ 16 := by
    have hPow : ‖(2 : ℂ) ^ (s + 1)‖ = 8 := by
      have h := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (s + 1)
      norm_num [s] at h
      exact h
    rw [norm_mul, hPow]
    norm_num
  unfold paperSquaredMellinNumerator
  calc
    _ ≤ (‖(32 : ℂ) * (∫ u in (0 : ℝ)..(1 / 4 : ℝ), (u : ℂ) ^ (s + 1))‖ +
          ‖(2 : ℂ) * (∫ u in (2 : ℝ)..3, (u : ℂ) ^ (s + 1))‖) +
          ‖(8 : ℂ) * (1 / 4 : ℂ) ^ (s + 1)‖ + ‖(2 : ℂ) * (2 : ℂ) ^ (s + 1)‖ := by
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 73 := by linarith

theorem squaredMellin_rightLine_denominator_lower (t : ℝ) :
    1 + t ^ 2 ≤ ‖((2 : ℂ) + (t : ℂ) * I) * (((2 : ℂ) + (t : ℂ) * I) + 1)‖ := by
  let s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have h1 : ‖s‖ ^ 2 = 4 + t ^ 2 := by rw [Complex.sq_norm]; simp [s, Complex.normSq_apply]; ring
  have h2 : ‖s + 1‖ ^ 2 = 9 + t ^ 2 := by
    rw [Complex.sq_norm]; simp [s, Complex.normSq_apply]; ring
  have hCompare : ‖s‖ ≤ ‖s + 1‖ := by nlinarith [norm_nonneg s, norm_nonneg (s + 1)]
  change 1 + t ^ 2 ≤ ‖s * (s + 1)‖
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left hCompare (norm_nonneg s)]

theorem norm_paperSquaredMellin_rightLine_le (t : ℝ) :
    ‖paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 73 / (1 + t ^ 2) := by
  rw [paperSquaredMellin_eq_numerator (by norm_num), norm_div]
  exact (div_le_div_of_nonneg_right (norm_squaredMellinNumerator_rightLine_le t)
    (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (squaredMellin_rightLine_denominator_lower t))

theorem paperSquaredMellin_rightLine_continuous :
    Continuous (fun t : ℝ => paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)) := by
  have hPow (c : ℂ) (hc : c ≠ 0) (a : ℂ) :
      Continuous (fun t : ℝ => c ^ (((2 : ℂ) + (t : ℂ) * I) + a)) :=
    (continuous_const_cpow' hc).comp (by fun_prop)
  have hLine (a : ℂ) : Continuous (fun t : ℝ => ((2 : ℂ) + (t : ℂ) * I) + a) := by fun_prop
  have hDen (t : ℝ) (a : ℝ) (ha : 0 ≤ a) :
      ((2 : ℂ) + (t : ℂ) * I) + (a : ℂ) ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp at hRe
    linarith
  have hFormula : (fun t : ℝ => paperSquaredMellin ((2 : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ =>
        16 * (1 / 4 : ℂ) ^ (((2 : ℂ) + (t : ℂ) * I) + 2) /
            (((2 : ℂ) + (t : ℂ) * I) + 2) +
          ((2 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) -
            (1 / 4 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I) +
          (9 * ((3 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) -
              (2 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I) -
            6 * ((3 : ℂ) ^ (((2 : ℂ) + (t : ℂ) * I) + 1) -
              (2 : ℂ) ^ (((2 : ℂ) + (t : ℂ) * I) + 1)) /
              (((2 : ℂ) + (t : ℂ) * I) + 1) +
            ((3 : ℂ) ^ (((2 : ℂ) + (t : ℂ) * I) + 2) -
              (2 : ℂ) ^ (((2 : ℂ) + (t : ℂ) * I) + 2)) /
              (((2 : ℂ) + (t : ℂ) * I) + 2)) := by
    funext t
    exact paperSquaredMellin_eq_pieces (by norm_num)
  rw [hFormula]
  have hP2 := hPow 2 (by norm_num)
  have hP3 := hPow 3 (by norm_num)
  have hPQ := hPow (1 / 4) (by norm_num)
  have hC2 : Continuous (fun t : ℝ => (2 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) := by
    simpa only [add_zero] using hP2 0
  have hC3 : Continuous (fun t : ℝ => (3 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) := by
    simpa only [add_zero] using hP3 0
  have hCQ : Continuous (fun t : ℝ => (1 / 4 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) := by
    simpa only [add_zero] using hPQ 0
  have hL0 : Continuous (fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) := by fun_prop
  exact (((continuous_const.mul (hPQ 2)).div (hLine 2) (fun t => hDen t 2 (by norm_num))).add
    ((hC2.sub hCQ).div hL0 (fun t => by simpa using hDen t 0 (by norm_num)))).add
      ((((continuous_const.mul (hC3.sub hC2)).div hL0
        (fun t => by simpa using hDen t 0 (by norm_num))).sub
        ((continuous_const.mul ((hP3 1).sub (hP2 1))).div (hLine 1)
          (fun t => hDen t 1 (by norm_num)))).add
        (((hP3 2).sub (hP2 2)).div (hLine 2) (fun t => hDen t 2 (by norm_num))))

theorem paperSquaredMellin_verticalIntegrable_two : VerticalIntegrable paperSquaredMellin 2 := by
  apply (integrable_inv_one_add_sq.const_mul 73).mono'
    paperSquaredMellin_rightLine_continuous.aestronglyMeasurable
  filter_upwards with t
  simpa only [div_eq_mul_inv] using norm_paperSquaredMellin_rightLine_le t

theorem paperSquaredWeight_mellin_inversion {x : ℝ} (hx : 0 < x) :
    mellinInv 2 paperSquaredMellin x = paperSquaredWeight x := by
  have hM : paperSquaredMellin = mellin paperSquaredWeight := funext paperSquaredMellin_eq_mellin
  rw [hM]
  apply mellinInv_mellin_eq 2 paperSquaredWeight hx
    (paperSquaredMellin_mellinConvergent (by norm_num))
  · rw [← hM]
    exact paperSquaredMellin_verticalIntegrable_two
  · exact paperSquaredWeight_continuous.continuousAt

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperSquaredWeight_mellin_inversion
#print axioms GoldbachAudit.PaperA.paperSquaredWeight_mellin_inversion
