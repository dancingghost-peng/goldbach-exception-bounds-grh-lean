import GoldbachAudit.PaperAWeight
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import PaperAZetaKernel

/-!
The Mellin transform of the actual squared Paper A weight. The calculation
uses ordinary interval integrals on its three polynomial pieces, including
the corners at 1/4 and 2. No Stieltjes-integral assumption is introduced.
-/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set intervalIntegral

namespace GoldbachAudit.PaperA

/-- The actual squared-weight Mellin integral from the paper. -/
def paperSquaredMellin (s : ℂ) : ℂ :=
  ∫ u : ℝ in Ioo 0 3, (paperWeight u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1)

theorem paperSquaredMellin_eq_interval (s : ℂ) :
    paperSquaredMellin s =
      ∫ u in (0 : ℝ)..3, (paperWeight u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
    integral_Ioc_eq_integral_Ioo]
  rfl

/-- The apparent singularity of the power at zero is integrable for `re s > 0`. -/
theorem paperSquaredMellin_intervalIntegrable {s : ℂ} (hs : 0 < s.re) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => (paperWeight u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1))
      volume a b := by
  have hpow : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s - 1)) volume a b :=
    intervalIntegrable_cpow' (by simp only [sub_re, one_re]; linarith)
  exact hpow.continuousOn_mul
    (((Complex.continuous_ofReal.comp paperWeight_continuous).pow 2).continuousOn)

theorem paperSquaredMellin_integrableOn {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => (paperWeight u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1))
      (Ioo 0 3) :=
  (paperSquaredMellin_intervalIntegrable hs 0 3).1.mono_set Ioo_subset_Ioc_self

theorem mul_cpow_sub_one {u : ℝ} (hu : 0 < u) (s : ℂ) :
    (u : ℂ) * (u : ℂ) ^ (s - 1) = (u : ℂ) ^ s := by
  have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  calc
    _ = (u : ℂ) ^ (1 : ℂ) * (u : ℂ) ^ (s - 1) := by rw [Complex.cpow_one]
    _ = (u : ℂ) ^ s := by rw [← Complex.cpow_add _ _ hne]; congr 1; ring

theorem sq_mul_cpow_sub_one {u : ℝ} (hu : 0 < u) (s : ℂ) :
    (u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1) = (u : ℂ) ^ (s + 1) := by
  have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  calc
    _ = (u : ℂ) ^ (2 : ℂ) * (u : ℂ) ^ (s - 1) := by rw [Complex.cpow_two]
    _ = (u : ℂ) ^ (s + 1) := by rw [← Complex.cpow_add _ _ hne]; congr 1; ring

set_option maxHeartbeats 1000000 in
/-- Direct integration of the rising quadratic piece. -/
theorem paperSquaredMellin_rising {s : ℂ} (hs : 0 < s.re) :
    (∫ u in (0 : ℝ)..(1 / 4 : ℝ), (paperWeight u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1)) =
      16 * (1 / 4 : ℂ) ^ (s + 2) / (s + 2) := by
  have hs2 : s + 2 ≠ 0 := by
    intro h; have hr := congrArg Complex.re h; simp at hr; linarith
  calc
    _ = ∫ u in (0 : ℝ)..(1 / 4 : ℝ), (16 : ℂ) * (u : ℂ) ^ (s + 1) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      intro u hu
      dsimp only
      rw [paperWeight_rising hu.1.le hu.2.le]
      push_cast
      calc
        ((4 : ℂ) * (u : ℂ)) ^ 2 * (u : ℂ) ^ (s - 1) =
            16 * ((u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1)) := by ring
        _ = 16 * (u : ℂ) ^ (s + 1) := by rw [sq_mul_cpow_sub_one hu.1]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        integral_cpow (Or.inl (by simp only [add_re, one_re]; linarith : -1 < (s + 1).re))]
      have he : s + 1 + 1 = s + 2 := by ring
      rw [he]
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        Complex.ofReal_zero, Complex.zero_cpow hs2, sub_zero]
      ring

/-- Direct integration of the constant plateau. -/
theorem paperSquaredMellin_plateau {s : ℂ} (hs : 0 < s.re) :
    (∫ u in (1 / 4 : ℝ)..2, (paperWeight u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1)) =
      ((2 : ℂ) ^ s - (1 / 4 : ℂ) ^ s) / s := by
  calc
    _ = ∫ u in (1 / 4 : ℝ)..2, (u : ℂ) ^ (s - 1) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2)
      intro u hu
      dsimp only
      rw [paperWeight_plateau hu.1.le hu.2.le]
      simp
    _ = _ := by
      rw [integral_cpow (Or.inl (by simp only [sub_re, one_re]; linarith : -1 < (s - 1).re))]
      simp

set_option maxHeartbeats 1000000 in
/-- Direct integration of the falling quadratic piece. -/
theorem paperSquaredMellin_falling {s : ℂ} (hs : 0 < s.re) :
    (∫ u in (2 : ℝ)..3, (paperWeight u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1)) =
      9 * ((3 : ℂ) ^ s - (2 : ℂ) ^ s) / s -
        6 * ((3 : ℂ) ^ (s + 1) - (2 : ℂ) ^ (s + 1)) / (s + 1) +
          ((3 : ℂ) ^ (s + 2) - (2 : ℂ) ^ (s + 2)) / (s + 2) := by
  have h0 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s - 1)) volume 2 3 :=
    intervalIntegrable_cpow' (by simp only [sub_re, one_re]; linarith)
  have h1 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ s) volume 2 3 :=
    intervalIntegrable_cpow' (by linarith)
  have h2 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s + 1)) volume 2 3 :=
    intervalIntegrable_cpow' (by simp only [add_re, one_re]; linarith)
  calc
    _ = ∫ u in (2 : ℝ)..3, (9 : ℂ) * (u : ℂ) ^ (s - 1) -
        6 * (u : ℂ) ^ s + (u : ℂ) ^ (s + 1) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (2 : ℝ) ≤ 3)
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      dsimp only
      rw [paperWeight_falling hu.1.le hu.2.le]
      push_cast
      calc
        ((3 : ℂ) - (u : ℂ)) ^ 2 * (u : ℂ) ^ (s - 1) =
            9 * (u : ℂ) ^ (s - 1) - 6 * ((u : ℂ) * (u : ℂ) ^ (s - 1)) +
              (u : ℂ) ^ 2 * (u : ℂ) ^ (s - 1) := by ring
        _ = _ := by rw [mul_cpow_sub_one hu0, sq_mul_cpow_sub_one hu0]
    _ = _ := by
      rw [intervalIntegral.integral_add ((h0.const_mul 9).sub (h1.const_mul 6)) h2,
        intervalIntegral.integral_sub (h0.const_mul 9) (h1.const_mul 6),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cpow (r := s - 1) (Or.inl (by simp only [sub_re, one_re]; linarith)),
        integral_cpow (r := s) (Or.inl (by linarith)),
        integral_cpow (r := s + 1) (Or.inl (by simp only [add_re, one_re]; linarith))]
      have he : s + 1 + 1 = s + 2 := by ring
      simp only [sub_add_cancel, he, Complex.ofReal_ofNat]
      ring

/-- Exact piecewise analytic formula for the actual squared-weight Mellin transform. -/
theorem paperSquaredMellin_eq_pieces {s : ℂ} (hs : 0 < s.re) :
    paperSquaredMellin s =
      16 * (1 / 4 : ℂ) ^ (s + 2) / (s + 2) +
        ((2 : ℂ) ^ s - (1 / 4 : ℂ) ^ s) / s +
          (9 * ((3 : ℂ) ^ s - (2 : ℂ) ^ s) / s -
            6 * ((3 : ℂ) ^ (s + 1) - (2 : ℂ) ^ (s + 1)) / (s + 1) +
              ((3 : ℂ) ^ (s + 2) - (2 : ℂ) ^ (s + 2)) / (s + 2)) := by
  have hSplit1 := intervalIntegral.integral_add_adjacent_intervals
    (paperSquaredMellin_intervalIntegrable hs 0 (1 / 4))
    (paperSquaredMellin_intervalIntegrable hs (1 / 4) 2)
  have hSplit2 := intervalIntegral.integral_add_adjacent_intervals
    (paperSquaredMellin_intervalIntegrable hs 0 2)
    (paperSquaredMellin_intervalIntegrable hs 2 3)
  rw [paperSquaredMellin_eq_interval, ← hSplit2, ← hSplit1,
    paperSquaredMellin_rising hs, paperSquaredMellin_plateau hs, paperSquaredMellin_falling hs]

/-- The four terms of `df'`, expressed entirely by ordinary integrals and atoms. -/
def paperSquaredMellinNumerator (s : ℂ) : ℂ :=
  (32 : ℂ) * (∫ u in (0 : ℝ)..(1 / 4 : ℝ), (u : ℂ) ^ (s + 1)) +
    (2 : ℂ) * (∫ u in (2 : ℝ)..3, (u : ℂ) ^ (s + 1)) -
      8 * (1 / 4 : ℂ) ^ (s + 1) - 2 * (2 : ℂ) ^ (s + 1)

set_option maxHeartbeats 1500000 in
/-- The two integration-by-parts identity, verified from the actual piecewise integral. -/
theorem paperSquaredMellin_eq_numerator {s : ℂ} (hs : 0 < s.re) :
    paperSquaredMellin s = paperSquaredMellinNumerator s / (s * (s + 1)) := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have hr := congrArg Complex.re h; simp at hr; linarith
  have hs2 : s + 2 ≠ 0 := by
    intro h; have hr := congrArg Complex.re h; simp at hr; linarith
  have hA := integral_cpow (a := (0 : ℝ)) (b := (1 / 4 : ℝ)) (r := s + 1)
    (Or.inl (by simp only [add_re, one_re]; linarith : -1 < (s + 1).re))
  have hB := integral_cpow (a := (2 : ℝ)) (b := (3 : ℝ)) (r := s + 1)
    (Or.inl (by simp only [add_re, one_re]; linarith : -1 < (s + 1).re))
  have he : s + 1 + 1 = s + 2 := by ring
  rw [he] at hA hB
  simp only [Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.zero_cpow hs2, sub_zero] at hA hB
  rw [paperSquaredMellin_eq_pieces hs, paperSquaredMellinNumerator, hA, hB]
  simp only [Complex.cpow_add s 1 (by norm_num : (1 / 4 : ℂ) ≠ 0),
    Complex.cpow_add s 2 (by norm_num : (1 / 4 : ℂ) ≠ 0),
    Complex.cpow_add s 1 (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_add s 2 (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_add s 1 (by norm_num : (3 : ℂ) ≠ 0),
    Complex.cpow_add s 2 (by norm_num : (3 : ℂ) ≠ 0), Complex.cpow_one, Complex.cpow_two]
  field_simp [hs0, hs1, hs2]
  ring

theorem two_rpow_three_halves_le_three : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
  have hSqrt : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← Real.sqrt_eq_rpow]
  linarith

theorem three_rpow_three_halves_le_eleven_halves :
    (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 11 / 2 := by
  have hSqrt : Real.sqrt 3 ≤ 11 / 6 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, ← Real.sqrt_eq_rpow]
  linarith

/-- The rising density contributes at most one to the numerator. -/
theorem norm_squaredMellin_rising_density_le_one {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(32 : ℂ) * (∫ u in (0 : ℝ)..(1 / 4 : ℝ), (u : ℂ) ^ (s + 1))‖ ≤ 1 := by
  have hIntegral : ‖∫ u in (0 : ℝ)..(1 / 4 : ℝ), (u : ℂ) ^ (s + 1)‖ ≤ 1 / 32 := by
    calc
      _ ≤ ∫ u in (0 : ℝ)..(1 / 4 : ℝ), u := by
        apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (Filter.Eventually.of_forall ?_) (continuous_id.intervalIntegrable _ _)
        intro u hu
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
        have h := Real.rpow_le_rpow_of_exponent_ge hu.1 (by linarith [hu.2] : u ≤ 1)
          (by simp only [add_re, one_re]; linarith : (1 : ℝ) ≤ (s + 1).re)
        simpa only [Real.rpow_one, id_eq] using h
      _ = 1 / 32 := by rw [integral_id]; norm_num
  rw [norm_mul]
  norm_num
  linarith

/-- The falling density contributes at most eleven to the numerator. -/
theorem norm_squaredMellin_falling_density_le_eleven {s : ℂ} (hs : s.re ≤ 1 / 2) :
    ‖(2 : ℂ) * (∫ u in (2 : ℝ)..3, (u : ℂ) ^ (s + 1))‖ ≤ 11 := by
  have hIntegral : ‖∫ u in (2 : ℝ)..3, (u : ℂ) ^ (s + 1)‖ ≤ 11 / 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (2 : ℝ)) (b := (3 : ℝ)) (C := (11 / 2 : ℝ))
      (f := fun u : ℝ => (u : ℂ) ^ (s + 1)) (fun u hu => ?_)
    · norm_num at h
      exact h
    · rw [uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hu
      have hu0 : 0 < u := by linarith [hu.1]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      calc
        u ^ (s + 1).re ≤ u ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hu.1])
            (by simp only [add_re, one_re]; linarith)
        _ ≤ (3 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hu0.le hu.2 (by norm_num)
        _ ≤ 11 / 2 := three_rpow_three_halves_le_eleven_halves
  rw [norm_mul]
  norm_num
  linarith

/-- The corner at one quarter contributes at most two. -/
theorem norm_squaredMellin_first_atom_le_two {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(8 : ℂ) * (1 / 4 : ℂ) ^ (s + 1)‖ ≤ 2 := by
  have hNorm : ‖(1 / 4 : ℂ) ^ (s + 1)‖ = (1 / 4 : ℝ) ^ (s + 1).re := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 1 / 4) (s + 1)
  have hPow : (1 / 4 : ℝ) ^ (s + 1).re ≤ 1 / 4 := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
      (by simp only [add_re, one_re]; linarith : (1 : ℝ) ≤ (s + 1).re)
    simpa only [Real.rpow_one] using h
  rw [norm_mul, hNorm]
  norm_num at hPow ⊢
  linarith

/-- The corner at two contributes at most six. -/
theorem norm_squaredMellin_second_atom_le_six {s : ℂ} (hs : s.re ≤ 1 / 2) :
    ‖(2 : ℂ) * (2 : ℂ) ^ (s + 1)‖ ≤ 6 := by
  have hNorm : ‖(2 : ℂ) ^ (s + 1)‖ = (2 : ℝ) ^ (s + 1).re := by
    simpa only [Complex.ofReal_ofNat] using
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (s + 1)
  have hPow : (2 : ℝ) ^ (s + 1).re ≤ 3 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by simp only [add_re, one_re]; linarith : (s + 1).re ≤ (3 / 2 : ℝ))).trans
      two_rpow_three_halves_le_three
  rw [norm_mul, hNorm]
  norm_num at hPow ⊢
  linarith

/-- Explicit total-variation budget, proved from the four actual terms. -/
theorem norm_paperSquaredMellinNumerator_le_twenty {s : ℂ}
    (hLow : 1 / 4 ≤ s.re) (hHigh : s.re ≤ 1 / 2) :
    ‖paperSquaredMellinNumerator s‖ ≤ 20 := by
  have hs : 0 ≤ s.re := by linarith
  have hA := norm_squaredMellin_rising_density_le_one hs
  have hB := norm_squaredMellin_falling_density_le_eleven hHigh
  have hC := norm_squaredMellin_first_atom_le_two hs
  have hD := norm_squaredMellin_second_atom_le_six hHigh
  unfold paperSquaredMellinNumerator
  calc
    _ ≤ (‖(32 : ℂ) * (∫ u in (0 : ℝ)..(1 / 4 : ℝ), (u : ℂ) ^ (s + 1))‖ +
        ‖(2 : ℂ) * (∫ u in (2 : ℝ)..3, (u : ℂ) ^ (s + 1))‖) +
          ‖(8 : ℂ) * (1 / 4 : ℂ) ^ (s + 1)‖ + ‖(2 : ℂ) * (2 : ℂ) ^ (s + 1)‖ :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 20 := by linarith

/-- The exact numerical Mellin decay bound used in the squared-weight energy argument. -/
theorem norm_paperSquaredMellin_le_twenty {s : ℂ}
    (hLow : 1 / 4 ≤ s.re) (hHigh : s.re ≤ 1 / 2) :
    ‖paperSquaredMellin s‖ ≤ 20 / ‖s * (s + 1)‖ := by
  rw [paperSquaredMellin_eq_numerator (by linarith : 0 < s.re), norm_div]
  exact div_le_div_of_nonneg_right
    (norm_paperSquaredMellinNumerator_le_twenty hLow hHigh) (norm_nonneg _)

/-- The explicit denominator comparison on the critical line. -/
theorem squaredMellin_halfLine_denominator_lower (t : ℝ) :
    ((3 / 2 : ℝ) ^ 2 + t ^ 2) / 3 ≤
      ‖((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1)‖ := by
  let z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hASq : ‖z‖ ^ 2 = (1 / 2 : ℝ) ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [z, Complex.normSq_apply]
    ring
  have hBSq : ‖z + 1‖ ^ 2 = (3 / 2 : ℝ) ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [z, Complex.normSq_apply]
    ring
  have hRatio : ‖z + 1‖ ≤ 3 * ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3 * ‖z‖)).mp
    nlinarith only [hASq, hBSq, sq_nonneg t]
  have hProduct := mul_le_mul_of_nonneg_right hRatio (norm_nonneg (z + 1))
  change ((3 / 2 : ℝ) ^ 2 + t ^ 2) / 3 ≤ ‖z * (z + 1)‖
  rw [norm_mul]
  nlinarith only [hProduct, hBSq]

/-- The explicit denominator comparison on the shifted contour. -/
theorem squaredMellin_quarterLine_denominator_lower (t : ℝ) :
    (1 + t ^ 2) / 4 ≤
      ‖((1 / 4 : ℂ) + (t : ℂ) * I) * (((1 / 4 : ℂ) + (t : ℂ) * I) + 1)‖ := by
  let z : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  have hASq : ‖z‖ ^ 2 = (1 / 4 : ℝ) ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [z, Complex.normSq_apply]
    ring
  have hBSq : ‖z + 1‖ ^ 2 = (5 / 4 : ℝ) ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [z, Complex.normSq_apply]
    ring
  have hSq : ((1 + t ^ 2) / 4) ^ 2 ≤ ‖z * (z + 1)‖ ^ 2 := by
    rw [norm_mul, mul_pow, hASq, hBSq]
    nlinarith only [sq_nonneg t, sq_nonneg (t ^ 2)]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hSq

/-- The actual kernel has the `80/(1+t²)` decay used on the shifted line. -/
theorem norm_paperSquaredMellin_quarterLine_le (t : ℝ) :
    ‖paperSquaredMellin ((1 / 4 : ℂ) + (t : ℂ) * I)‖ ≤ 80 / (1 + t ^ 2) := by
  have hF := norm_paperSquaredMellin_le_twenty
    (s := (1 / 4 : ℂ) + (t : ℂ) * I) (by norm_num) (by norm_num)
  calc
    _ ≤ 20 / ‖((1 / 4 : ℂ) + (t : ℂ) * I) * (((1 / 4 : ℂ) + (t : ℂ) * I) + 1)‖ := hF
    _ ≤ 20 / ((1 + t ^ 2) / 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (squaredMellin_quarterLine_denominator_lower t)
    _ = 80 / (1 + t ^ 2) := by rw [div_div_eq_mul_div]; ring

/-- Each critical-line Mellin value is dominated by forty times the proved zero kernel. -/
theorem norm_paperSquaredMellin_halfLine_le (t : ℝ) :
    ‖paperSquaredMellin ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      40 * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + t ^ 2)) := by
  have hF := norm_paperSquaredMellin_le_twenty
    (s := (1 / 2 : ℂ) + (t : ℂ) * I) (by norm_num) (by norm_num)
  calc
    _ ≤ 20 / ‖((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1)‖ := hF
    _ ≤ 20 / (((3 / 2 : ℝ) ^ 2 + t ^ 2) / 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (squaredMellin_halfLine_denominator_lower t)
    _ = 40 * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + t ^ 2)) := by
      rw [div_div_eq_mul_div]
      ring

set_option maxHeartbeats 1000000 in
/-- Under the original GRH, the actual multiplicity-indexed Mellin zero sum costs at most 240. -/
theorem paperSquaredMellin_zetaZero_norm_summable_and_le
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH) :
    Summable (fun p : Complex.Hadamard.divisorZeroIndex₀
        (fun w : ℂ => PaperAZetaFoundation.paperZetaCompletion (w + 2)) univ =>
      ‖paperSquaredMellin (Complex.Hadamard.divisorZeroIndex₀_val p + 2)‖) ∧
    (∑' p : Complex.Hadamard.divisorZeroIndex₀
        (fun w : ℂ => PaperAZetaFoundation.paperZetaCompletion (w + 2)) univ,
      ‖paperSquaredMellin (Complex.Hadamard.divisorZeroIndex₀_val p + 2)‖) ≤ 240 := by
  let g : ℂ → ℂ := fun w => PaperAZetaFoundation.paperZetaCompletion (w + 2)
  let rho : Complex.Hadamard.divisorZeroIndex₀ g univ → ℂ :=
    fun p => Complex.Hadamard.divisorZeroIndex₀_val p + 2
  have hg : Differentiable ℂ g :=
    PaperAZetaFoundation.paperZetaCompletion_differentiable.comp (by fun_prop)
  have hRho : ∀ p, (rho p).re = 1 / 2 := by
    intro p
    exact PaperAZetaFoundation.paperZetaCompletion_zero_re_eq_half grh
      (PaperADirichletFoundation.indexedZero_eq_zero hg p)
  let K : Complex.Hadamard.divisorZeroIndex₀ g univ → ℝ := fun p =>
    (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (Complex.Hadamard.divisorZeroIndex₀_val p).im ^ 2)
  have hKernel := PaperAZetaFoundation.paperZetaCompletion_zeroKernel_hasSum grh 0
  have hKernelSummable : Summable K := by
    simpa only [K, zero_sub, neg_sq] using hKernel.summable
  have hTerm : ∀ p, ‖paperSquaredMellin (rho p)‖ ≤ 40 * K p := by
    intro p
    have hEq : rho p = (1 / 2 : ℂ) + ((rho p).im : ℂ) * I := by
      apply Complex.ext <;> simp [hRho p]
    have h := norm_paperSquaredMellin_halfLine_le (rho p).im
    rw [← hEq] at h
    simpa [K, rho] using h
  have hMajor : Summable (fun p => 40 * K p) := hKernelSummable.mul_left 40
  have hNorm : Summable (fun p => ‖paperSquaredMellin (rho p)‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) hTerm hMajor
  refine ⟨hNorm, ?_⟩
  have hBudget : (∑' p, K p) ≤ (10 + Real.log 4) / 2 := by
    simpa only [K, zero_sub, neg_sq, abs_zero, add_zero] using
      PaperAZetaFoundation.paperZetaCompletion_zeroKernel_le_half_U grh 0
  have hLog : Real.log 4 ≤ 2 := by
    have hTwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hFour : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hFour]
    linarith
  calc
    _ ≤ ∑' p, 40 * K p := hNorm.tsum_le_tsum hTerm hMajor
    _ = 40 * ∑' p, K p := tsum_mul_left
    _ ≤ 40 * ((10 + Real.log 4) / 2) := mul_le_mul_of_nonneg_left hBudget (by norm_num)
    _ ≤ 240 := by linarith

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperSquaredMellin_eq_interval
#print axioms GoldbachAudit.PaperA.paperSquaredMellin_intervalIntegrable
#print axioms GoldbachAudit.PaperA.paperSquaredMellin_integrableOn
#print axioms GoldbachAudit.PaperA.mul_cpow_sub_one
#print axioms GoldbachAudit.PaperA.sq_mul_cpow_sub_one
#print axioms GoldbachAudit.PaperA.paperSquaredMellin_rising
#print axioms GoldbachAudit.PaperA.paperSquaredMellin_plateau
#print axioms GoldbachAudit.PaperA.paperSquaredMellin_falling
#print axioms GoldbachAudit.PaperA.paperSquaredMellin_eq_pieces
#print axioms GoldbachAudit.PaperA.paperSquaredMellin_eq_numerator
#print axioms GoldbachAudit.PaperA.two_rpow_three_halves_le_three
#print axioms GoldbachAudit.PaperA.three_rpow_three_halves_le_eleven_halves
#print axioms GoldbachAudit.PaperA.norm_squaredMellin_rising_density_le_one
#print axioms GoldbachAudit.PaperA.norm_squaredMellin_falling_density_le_eleven
#print axioms GoldbachAudit.PaperA.norm_squaredMellin_first_atom_le_two
#print axioms GoldbachAudit.PaperA.norm_squaredMellin_second_atom_le_six
#print axioms GoldbachAudit.PaperA.norm_paperSquaredMellinNumerator_le_twenty
#print axioms GoldbachAudit.PaperA.norm_paperSquaredMellin_le_twenty
#print axioms GoldbachAudit.PaperA.squaredMellin_halfLine_denominator_lower
#print axioms GoldbachAudit.PaperA.squaredMellin_quarterLine_denominator_lower
#print axioms GoldbachAudit.PaperA.norm_paperSquaredMellin_quarterLine_le
#print axioms GoldbachAudit.PaperA.norm_paperSquaredMellin_halfLine_le
#print axioms GoldbachAudit.PaperA.paperSquaredMellin_zetaZero_norm_summable_and_le
