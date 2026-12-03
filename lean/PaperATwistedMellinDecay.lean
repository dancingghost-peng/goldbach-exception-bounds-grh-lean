import PaperATwistedMellin
import PaperATwistedMellinAnalytic
import PaperASquaredMellinInversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The genuine second integration by parts, including all three corner atoms. -/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set

namespace GoldbachAudit.PaperA

def paperTwistedMellinAtoms (B : ℝ) (s : ℂ) : ℂ :=
  4 * paperTwist B (1 / 4) * (1 / 4 : ℂ) ^ (s + 1) -
    paperTwist B 3 * (3 : ℂ) ^ (s + 1) + paperTwist B 2 * (2 : ℂ) ^ (s + 1)

theorem paperTwistedSlopeMellin_integration_by_parts {s : ℂ} (hs : 0 < s.re) (B : ℝ) :
    (s + 1) * paperTwistedSlopeMellin B s +
      paperTwistFrequency B * paperTwistedSlopeMellin B (s + 1) =
        paperTwistedMellinAtoms B s := by
  have hs1 : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have hs1ne : s + 1 ≠ 0 := by intro h; have hr := congrArg Complex.re h; norm_num at hr; linarith
  have hL := affineTwistMellin_integration_by_parts hs1 B 1 0
    (a := (0 : ℝ)) (b := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hR := affineTwistMellin_integration_by_parts hs1 B 1 0
    (a := (2 : ℝ)) (b := (3 : ℝ)) (by norm_num) (by norm_num)
  rw [affineTwistDerivative_integral_split hs1] at hL hR
  simp only [zero_mul, add_zero, one_mul, zero_add, add_sub_cancel_right,
    Complex.ofReal_zero, Complex.zero_cpow hs1ne, mul_zero, sub_zero,
    Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one] at hL hR
  unfold paperTwistedSlopeMellin paperTwistedMellinAtoms
  linear_combination 4 * hL - hR

def paperTwistedMellinNumerator (B : ℝ) (s : ℂ) : ℂ :=
  -(paperTwistedMellinAtoms B s) +
    2 * paperTwistFrequency B * paperTwistedSlopeMellin B (s + 1) +
      paperTwistFrequency B ^ 2 * paperTwistedMellin B (s + 2)

theorem paperTwistedMellin_numerator_identity {s : ℂ} (hs : 0 < s.re) (B : ℝ) :
    s * (s + 1) * paperTwistedMellin B s = paperTwistedMellinNumerator B s := by
  have hs1 : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have hFirst := paperTwistedMellin_integration_by_parts hs B
  have hSecond := paperTwistedMellin_integration_by_parts hs1 B
  have hSlope := paperTwistedSlopeMellin_integration_by_parts hs B
  have hShift : s + 1 + 1 = s + 2 := by ring
  rw [hShift] at hSecond
  unfold paperTwistedMellinNumerator
  linear_combination (s + 1) * hFirst - paperTwistFrequency B * hSecond - hSlope

theorem paperTwistedMellin_eq_numerator {s : ℂ} (hs : 0 < s.re) (B : ℝ) :
    paperTwistedMellin B s = paperTwistedMellinNumerator B s / (s * (s + 1)) := by
  have hs0 : s ≠ 0 := by intro h; subst s; norm_num at hs
  have hs1 : s + 1 ≠ 0 := by intro h; have hr := congrArg Complex.re h; norm_num at hr; linarith
  apply (eq_div_iff (mul_ne_zero hs0 hs1)).mpr
  linear_combination paperTwistedMellin_numerator_identity hs B

theorem norm_twist_mul_cpow_le_twenty_seven (B : ℝ) {s : ℂ}
    (hLo : 0 ≤ s.re) (hHi : s.re ≤ 2) {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 3) :
    ‖paperTwist B u * (u : ℂ) ^ (s + 1)‖ ≤ 27 := by
  rw [norm_mul, norm_paperTwist, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  by_cases hu1 : u ≤ 1
  · exact (Real.rpow_le_one hu.le hu1 (by simp only [add_re, one_re]; linarith)).trans (by norm_num)
  · calc
      _ ≤ u ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by simp only [add_re, one_re]; linarith)
      _ = u ^ (3 : ℕ) := Real.rpow_natCast _ _
      _ ≤ (3 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hu.le hu3 3
      _ = 27 := by norm_num

theorem norm_paperTwistedMellinAtoms_le (B : ℝ) {s : ℂ}
    (hLo : 0 ≤ s.re) (hHi : s.re ≤ 2) : ‖paperTwistedMellinAtoms B s‖ ≤ 162 := by
  have hQuarter := norm_twist_mul_cpow_le_twenty_seven B hLo hHi
    (u := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hThree := norm_twist_mul_cpow_le_twenty_seven B hLo hHi
    (u := (3 : ℝ)) (by norm_num) (by norm_num)
  have hTwo := norm_twist_mul_cpow_le_twenty_seven B hLo hHi
    (u := (2 : ℝ)) (by norm_num) (by norm_num)
  norm_num only [Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one] at hQuarter hThree hTwo
  unfold paperTwistedMellinAtoms
  have hFirst : ‖(4 : ℂ) * paperTwist B (1 / 4) * (1 / 4 : ℂ) ^ (s + 1)‖ ≤ 108 := by
    have h := mul_le_mul_of_nonneg_left hQuarter (by norm_num : (0 : ℝ) ≤ 4)
    norm_num only [norm_mul, norm_ofNat, mul_assoc] at h ⊢
    exact h
  exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
    (by linarith)

theorem norm_paperTwistedSlopeMellin_succ_le (B : ℝ) {s : ℂ}
    (hLo : 0 ≤ s.re) (hHi : s.re ≤ 2) : ‖paperTwistedSlopeMellin B (s + 1)‖ ≤ 54 := by
  have hRise : ‖∫ u in (0 : ℝ)..(1 / 4 : ℝ), paperTwist B u * (u : ℂ) ^ (s + 1)‖ ≤ 27 / 4 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (1 / 4 : ℝ)) (C := (27 : ℝ))
      (f := fun u : ℝ => paperTwist B u * (u : ℂ) ^ (s + 1)) (fun u hu => by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hu
        exact norm_twist_mul_cpow_le_twenty_seven B hLo hHi hu.1 (by linarith [hu.2]))
    norm_num at h
    exact h
  have hFall : ‖∫ u in (2 : ℝ)..3, paperTwist B u * (u : ℂ) ^ (s + 1)‖ ≤ 27 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (2 : ℝ)) (b := (3 : ℝ)) (C := (27 : ℝ))
      (f := fun u : ℝ => paperTwist B u * (u : ℂ) ^ (s + 1)) (fun u hu => by
        rw [uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hu
        exact norm_twist_mul_cpow_le_twenty_seven B hLo hHi (by linarith [hu.1]) hu.2)
    norm_num at h
    exact h
  unfold paperTwistedSlopeMellin
  have h := norm_sub_le ((4 : ℂ) *
    (∫ u in (0 : ℝ)..(1 / 4 : ℝ), paperTwist B u * (u : ℂ) ^ (s + 1)))
      (∫ u in (2 : ℝ)..3, paperTwist B u * (u : ℂ) ^ (s + 1))
  rw [norm_mul] at h
  norm_num at h
  linarith

theorem norm_paperTwistedMellin_add_two_le (B : ℝ) {s : ℂ}
    (hLo : 0 ≤ s.re) (hHi : s.re ≤ 2) : ‖paperTwistedMellin B (s + 2)‖ ≤ 81 := by
  unfold paperTwistedMellin
  have hShift : s + 2 - 1 = s + 1 := by ring
  rw [hShift]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (3 : ℝ)) (C := (27 : ℝ))
    (f := fun u : ℝ => (paperWeight u : ℂ) * paperTwist B u * (u : ℂ) ^ (s + 1))
    (fun u hu => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 3)] at hu
      rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (paperWeight_nonneg u)]
      exact (mul_le_mul_of_nonneg_left
        (norm_twist_mul_cpow_le_twenty_seven B hLo hHi hu.1 hu.2) (paperWeight_nonneg u)).trans
          (by nlinarith [paperWeight_le_one u]))
  norm_num at h
  exact h

def paperTwistedMellinDecayConstant (B : ℝ) : ℝ :=
  162 + 108 * ‖paperTwistFrequency B‖ + 81 * ‖paperTwistFrequency B‖ ^ 2

theorem paperTwistedMellinDecayConstant_nonneg (B : ℝ) :
    0 ≤ paperTwistedMellinDecayConstant B := by unfold paperTwistedMellinDecayConstant; positivity

theorem norm_paperTwistedMellinNumerator_le (B : ℝ) {s : ℂ}
    (hLo : 0 ≤ s.re) (hHi : s.re ≤ 2) :
    ‖paperTwistedMellinNumerator B s‖ ≤ paperTwistedMellinDecayConstant B := by
  have hAtoms := norm_paperTwistedMellinAtoms_le B hLo hHi
  have hSlope := norm_paperTwistedSlopeMellin_succ_le B hLo hHi
  have hMellin := norm_paperTwistedMellin_add_two_le B hLo hHi
  unfold paperTwistedMellinNumerator paperTwistedMellinDecayConstant
  have hNorm := (norm_add_le
    (-(paperTwistedMellinAtoms B s) +
      2 * paperTwistFrequency B * paperTwistedSlopeMellin B (s + 1))
    (paperTwistFrequency B ^ 2 * paperTwistedMellin B (s + 2))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
  simp only [norm_neg, norm_mul, norm_pow, norm_ofNat] at hNorm
  nlinarith [mul_le_mul_of_nonneg_left hSlope (by positivity : 0 ≤ 2 * ‖paperTwistFrequency B‖),
    mul_le_mul_of_nonneg_left hMellin (sq_nonneg ‖paperTwistFrequency B‖)]

theorem norm_paperTwistedMellin_horizontal_le (B : ℝ) {sigma t : ℝ}
    (hLo : 1 / 4 ≤ sigma) (hHi : sigma ≤ 2) (hT : 0 < |t|) :
    ‖paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
      paperTwistedMellinDecayConstant B / t ^ 2 := by
  let s : ℂ := (sigma : ℂ) + (t : ℂ) * I
  have hs0 : 0 < s.re := by norm_num [s]; linarith
  have ht0 : t ≠ 0 := by intro h; simp [h] at hT
  have hDen : t ^ 2 ≤ ‖s * (s + 1)‖ := by
    have h1 : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
    have h2 : |t| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
    rw [norm_mul]
    simpa only [← pow_two, sq_abs] using mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg s)
  change ‖paperTwistedMellin B s‖ ≤ _
  rw [paperTwistedMellin_eq_numerator hs0, norm_div]
  exact (div_le_div_of_nonneg_right
    (norm_paperTwistedMellinNumerator_le B hs0.le (by simpa [s] using hHi)) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (paperTwistedMellinDecayConstant_nonneg B)
        (sq_pos_of_ne_zero ht0) hDen)

theorem norm_paperTwistedMellin_rightLine_le (B t : ℝ) :
    ‖paperTwistedMellin B ((2 : ℂ) + (t : ℂ) * I)‖ ≤
      paperTwistedMellinDecayConstant B / (1 + t ^ 2) := by
  rw [paperTwistedMellin_eq_numerator (by norm_num), norm_div]
  exact (div_le_div_of_nonneg_right
    (norm_paperTwistedMellinNumerator_le B (by norm_num) (by norm_num)) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (paperTwistedMellinDecayConstant_nonneg B)
        (by positivity) (squaredMellin_rightLine_denominator_lower t))

theorem paperTwistedMellin_vertical_continuous (B sigma : ℝ) (hSigma : 0 < sigma) :
    Continuous (fun t : ℝ => paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hAnalytic := paperTwistedMellin_analyticAt B
    (s := (sigma : ℂ) + (t : ℂ) * I) (by simpa using hSigma)
  exact ContinuousAt.comp (f := fun t : ℝ => (sigma : ℂ) + (t : ℂ) * I)
    (x := t) hAnalytic.continuousAt (by fun_prop)

theorem paperTwistedMellin_verticalIntegrable_two (B : ℝ) :
    VerticalIntegrable (paperTwistedMellin B) 2 := by
  apply (integrable_inv_one_add_sq.const_mul (paperTwistedMellinDecayConstant B)).mono'
    (paperTwistedMellin_vertical_continuous B 2 (by norm_num)).aestronglyMeasurable
  filter_upwards with t
  simpa only [div_eq_mul_inv, Complex.ofReal_ofNat] using norm_paperTwistedMellin_rightLine_le B t

theorem paperTwistedWeight_mellin_inversion (B : ℝ) {x : ℝ} (hx : 0 < x) :
    mellinInv 2 (paperTwistedMellin B) x = paperTwistedWeight B x := by
  have hM : paperTwistedMellin B = mellin (paperTwistedWeight B) :=
    funext (paperTwistedMellin_eq_mellin B)
  rw [hM]
  apply mellinInv_mellin_eq 2 (paperTwistedWeight B) hx
    (paperTwistedMellin_mellinConvergent (by norm_num) B)
  · rw [← hM]
    exact paperTwistedMellin_verticalIntegrable_two B
  · exact (paperTwistedWeight_continuous B).continuousAt

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperTwistedSlopeMellin_integration_by_parts
#print axioms GoldbachAudit.PaperA.paperTwistedSlopeMellin_integration_by_parts
#check GoldbachAudit.PaperA.paperTwistedMellin_numerator_identity
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_numerator_identity
#check GoldbachAudit.PaperA.paperTwistedMellin_eq_numerator
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_eq_numerator
#check GoldbachAudit.PaperA.norm_paperTwistedMellin_horizontal_le
#print axioms GoldbachAudit.PaperA.norm_paperTwistedMellin_horizontal_le
#check GoldbachAudit.PaperA.paperTwistedWeight_mellin_inversion
#print axioms GoldbachAudit.PaperA.paperTwistedWeight_mellin_inversion
