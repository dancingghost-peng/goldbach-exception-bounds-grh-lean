import PaperASquaredMellin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.MellinInversion

/-! Actual piecewise integration by parts for the exponentially twisted Paper A Mellin weight. -/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
open scoped FourierTransform

namespace GoldbachAudit.PaperA

def paperTwistFrequency (B : ℝ) : ℂ := (2 * Real.pi * B : ℝ) * I

def paperTwist (B u : ℝ) : ℂ := Complex.exp (paperTwistFrequency B * (u : ℂ))

def paperTwistedMellin (B : ℝ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..3, (paperWeight u : ℂ) * paperTwist B u * (u : ℂ) ^ (s - 1)

theorem paperTwist_continuous (B : ℝ) : Continuous (paperTwist B) := by
  unfold paperTwist
  fun_prop

theorem paperTwist_hasDerivAt (B u : ℝ) :
    HasDerivAt (paperTwist B) (paperTwist B u * paperTwistFrequency B) u := by
  simpa only [paperTwist, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using!
    (Complex.ofRealCLM.hasDerivAt.const_mul (paperTwistFrequency B)).cexp

theorem affineTwistMellin_intervalIntegrable {s : ℂ} (hs : 0 < s.re)
    (B : ℝ) (c d : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ =>
      (c + d * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ (s - 1)) volume a b := by
  apply (intervalIntegrable_cpow' (by simp only [sub_re, one_re]; linarith)).continuousOn_mul
  have h : Continuous (fun u : ℝ => (c + d * (u : ℂ)) * paperTwist B u) := by
    exact (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).mul
      (paperTwist_continuous B)
  exact h.continuousOn

theorem affineTwistDerivative_intervalIntegrable {s : ℂ} (hs : 0 < s.re)
    (B : ℝ) (c d : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ =>
      (d + paperTwistFrequency B * (c + d * (u : ℂ))) * paperTwist B u * (u : ℂ) ^ s)
      volume a b := by
  apply (intervalIntegrable_cpow' (by linarith)).continuousOn_mul
  have h : Continuous (fun u : ℝ =>
      (d + paperTwistFrequency B * (c + d * (u : ℂ))) * paperTwist B u) := by
    exact (continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))).mul
        (paperTwist_continuous B)
  exact h.continuousOn

theorem affineTwistMellin_integration_by_parts {s : ℂ} (hs : 0 < s.re)
    (B : ℝ) (c d : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    s * (∫ u in a..b,
      (c + d * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ (s - 1)) +
      (∫ u in a..b, (d + paperTwistFrequency B * (c + d * (u : ℂ))) *
        paperTwist B u * (u : ℂ) ^ s) =
      (c + d * (b : ℂ)) * paperTwist B b * (b : ℂ) ^ s -
        (c + d * (a : ℂ)) * paperTwist B a * (a : ℂ) ^ s := by
  have hsne : s ≠ 0 := by intro h; subst s; norm_num at hs
  let f : ℝ → ℂ := fun u => (c + d * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ s
  let f' : ℝ → ℂ := fun u =>
    s * ((c + d * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ (s - 1)) +
      (d + paperTwistFrequency B * (c + d * (u : ℂ))) *
        paperTwist B u * (u : ℂ) ^ s
  have hPower : ContinuousOn (fun u : ℝ => (u : ℂ) ^ s) (Icc a b) := by
    intro u hu
    have h : ContinuousAt (fun z : ℂ => z ^ s) (u : ℂ) :=
      Complex.continuousAt_cpow_const_of_re_pos (.inl (by simpa using ha.trans hu.1)) hs
    exact (ContinuousAt.comp (f := fun u : ℝ => (u : ℂ)) (x := u)
      h Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hCoeff : Continuous (fun u : ℝ => (c + d * (u : ℂ)) * paperTwist B u) :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).mul
      (paperTwist_continuous B)
  have hCont : ContinuousOn f (Icc a b) := hCoeff.continuousOn.mul hPower
  have hDerivative (u : ℝ) (hu : u ∈ Ioo a b) : HasDerivAt f (f' u) u := by
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hLin : HasDerivAt (fun v : ℝ => c + d * (v : ℂ)) d u := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, zero_add] using!
        (hasDerivAt_const u c).add (Complex.ofRealCLM.hasDerivAt.const_mul d)
    have hPow := hasDerivAt_ofReal_cpow_const hu0 hsne
    convert! (hLin.mul (paperTwist_hasDerivAt B u)).mul hPow using 1
    dsimp only [f, f', Pi.mul_apply, Pi.add_apply]
    ring
  have hInt : IntervalIntegrable f' volume a b :=
    ((affineTwistMellin_intervalIntegrable hs B c d a b).const_mul s).add
      (affineTwistDerivative_intervalIntegrable hs B c d a b)
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hab hCont hDerivative hInt
  change (∫ u in a..b, s * ((c + d * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ (s - 1)) +
    (d + paperTwistFrequency B * (c + d * (u : ℂ))) * paperTwist B u * (u : ℂ) ^ s) = _ at hFTC
  rw [integral_add ((affineTwistMellin_intervalIntegrable hs B c d a b).const_mul s)
    (affineTwistDerivative_intervalIntegrable hs B c d a b), intervalIntegral.integral_const_mul] at hFTC
  exact hFTC

theorem paperTwistedMellin_intervalIntegrable {s : ℂ} (hs : 0 < s.re)
    (B a b : ℝ) :
    IntervalIntegrable (fun u : ℝ =>
      (paperWeight u : ℂ) * paperTwist B u * (u : ℂ) ^ (s - 1)) volume a b := by
  apply (intervalIntegrable_cpow' (by simp only [sub_re, one_re]; linarith)).continuousOn_mul
  exact ((Complex.continuous_ofReal.comp paperWeight_continuous).mul
    (paperTwist_continuous B)).continuousOn

theorem paperTwistedMellin_eq_affinePieces {s : ℂ} (hs : 0 < s.re) (B : ℝ) :
    paperTwistedMellin B s =
      (∫ u in (0 : ℝ)..(1 / 4 : ℝ),
        ((0 : ℂ) + 4 * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ (s - 1)) +
      (∫ u in (1 / 4 : ℝ)..2,
        ((1 : ℂ) + 0 * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ (s - 1)) +
      (∫ u in (2 : ℝ)..3,
        ((3 : ℂ) + (-1) * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ (s - 1)) := by
  let f : ℝ → ℂ := fun u =>
    (paperWeight u : ℂ) * paperTwist B u * (u : ℂ) ^ (s - 1)
  have hSplit1 := integral_add_adjacent_intervals
    (paperTwistedMellin_intervalIntegrable hs B 0 (1 / 4))
    (paperTwistedMellin_intervalIntegrable hs B (1 / 4) 2)
  have hSplit2 := integral_add_adjacent_intervals
    (paperTwistedMellin_intervalIntegrable hs B 0 2)
    (paperTwistedMellin_intervalIntegrable hs B 2 3)
  have hRising : (∫ u in (0 : ℝ)..(1 / 4 : ℝ), f u) =
      ∫ u in (0 : ℝ)..(1 / 4 : ℝ),
        ((0 : ℂ) + 4 * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ (s - 1) := by
    apply integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    intro u hu
    dsimp only [f]
    rw [paperWeight_rising hu.1.le hu.2.le]
    push_cast
    ring
  have hPlateau : (∫ u in (1 / 4 : ℝ)..2, f u) =
      ∫ u in (1 / 4 : ℝ)..2,
        ((1 : ℂ) + 0 * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ (s - 1) := by
    apply integral_congr_Ioo_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2)
    intro u hu
    dsimp only [f]
    rw [paperWeight_plateau hu.1.le hu.2.le]
    simp
  have hFalling : (∫ u in (2 : ℝ)..3, f u) =
      ∫ u in (2 : ℝ)..3,
        ((3 : ℂ) + (-1) * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ (s - 1) := by
    apply integral_congr_Ioo_of_le (by norm_num : (2 : ℝ) ≤ 3)
    intro u hu
    dsimp only [f]
    rw [paperWeight_falling hu.1.le hu.2.le]
    push_cast
    ring
  change (∫ u in (0 : ℝ)..3, f u) = _
  rw [← hRising, ← hPlateau, ← hFalling]
  linear_combination -hSplit1 - hSplit2

theorem affineTwistDerivative_integral_split {s : ℂ} (hs : 0 < s.re)
    (B : ℝ) (c d : ℂ) (a b : ℝ) :
    (∫ u in a..b, (d + paperTwistFrequency B * (c + d * (u : ℂ))) *
      paperTwist B u * (u : ℂ) ^ s) =
      d * (∫ u in a..b, paperTwist B u * (u : ℂ) ^ s) +
        paperTwistFrequency B * (∫ u in a..b,
          (c + d * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ s) := by
  have hs1 : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have hFirst : IntervalIntegrable (fun u : ℝ => paperTwist B u * (u : ℂ) ^ s) volume a b := by
    simpa only [one_mul, zero_mul, add_zero, add_sub_cancel_right] using
      affineTwistMellin_intervalIntegrable hs1 B 1 0 a b
  have hSecond : IntervalIntegrable (fun u : ℝ =>
      (c + d * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ s) volume a b := by
    simpa only [add_sub_cancel_right] using affineTwistMellin_intervalIntegrable hs1 B c d a b
  calc
    _ = ∫ u in a..b,
        d * (paperTwist B u * (u : ℂ) ^ s) +
          paperTwistFrequency B * ((c + d * (u : ℂ)) * paperTwist B u * (u : ℂ) ^ s) := by
      apply integral_congr
      intro u _
      ring
    _ = _ := by
      rw [integral_add (hFirst.const_mul d) (hSecond.const_mul (paperTwistFrequency B)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

def paperTwistedSlopeMellin (B : ℝ) (s : ℂ) : ℂ :=
  4 * (∫ u in (0 : ℝ)..(1 / 4 : ℝ), paperTwist B u * (u : ℂ) ^ s) -
    (∫ u in (2 : ℝ)..3, paperTwist B u * (u : ℂ) ^ s)

theorem paperTwistedMellin_integration_by_parts {s : ℂ} (hs : 0 < s.re) (B : ℝ) :
    s * paperTwistedMellin B s =
      -(paperTwistedSlopeMellin B s + paperTwistFrequency B * paperTwistedMellin B (s + 1)) := by
  have hs1 : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have hL := affineTwistMellin_integration_by_parts hs B 0 4
    (a := (0 : ℝ)) (b := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hM := affineTwistMellin_integration_by_parts hs B 1 0
    (a := (1 / 4 : ℝ)) (b := (2 : ℝ)) (by norm_num) (by norm_num)
  have hR := affineTwistMellin_integration_by_parts hs B 3 (-1)
    (a := (2 : ℝ)) (b := (3 : ℝ)) (by norm_num) (by norm_num)
  rw [affineTwistDerivative_integral_split hs] at hL hM hR
  rw [paperTwistedMellin_eq_affinePieces hs B, paperTwistedMellin_eq_affinePieces hs1 B]
  simp only [add_sub_cancel_right]
  unfold paperTwistedSlopeMellin
  norm_num only [Complex.ofReal_ofNat, Complex.ofReal_zero, Complex.ofReal_div,
    Complex.ofReal_one, zero_add, mul_one, zero_mul, add_zero, one_mul,
    mul_zero, zero_sub, neg_mul, one_mul, neg_one_mul] at hL hM hR ⊢
  linear_combination hL + hM + hR

def paperTwistedWeight (B u : ℝ) : ℂ := (paperWeight u : ℂ) * paperTwist B u

theorem paperTwistedWeight_continuous (B : ℝ) : Continuous (paperTwistedWeight B) :=
  (Complex.continuous_ofReal.comp paperWeight_continuous).mul (paperTwist_continuous B)

theorem norm_paperTwist (B u : ℝ) : ‖paperTwist B u‖ = 1 := by
  rw [paperTwist, Complex.norm_exp]
  norm_num [paperTwistFrequency]

theorem norm_paperTwistedWeight (B u : ℝ) : ‖paperTwistedWeight B u‖ = paperWeight u := by
  rw [paperTwistedWeight, norm_mul, norm_paperTwist, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (paperWeight_nonneg u)]

theorem paperTwistedMellin_mellinConvergent {s : ℂ} (hs : 0 < s.re) (B : ℝ) :
    MellinConvergent (paperTwistedWeight B) s := by
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) * paperTwistedWeight B u
  have hSmall : IntegrableOn f (Ioo 0 3) := by
    have h := (paperTwistedMellin_intervalIntegrable hs B 0 3).1.mono_set Ioo_subset_Ioc_self
    simpa only [f, paperTwistedWeight, mul_comm] using h
  have hIndicator := hSmall.integrable_indicator measurableSet_Ioo
  change IntegrableOn f (Ioi 0)
  apply hIndicator.integrableOn.congr_fun _ measurableSet_Ioi
  intro u hu
  by_cases h3 : u < 3
  · simp [indicator_of_mem (show u ∈ Ioo (0 : ℝ) 3 from ⟨hu, h3⟩)]
  · have hz : f u = 0 := by
      dsimp [f, paperTwistedWeight]
      rw [paperWeight_zero_right (le_of_not_gt h3)]
      simp
    simp [indicator_of_notMem (show u ∉ Ioo (0 : ℝ) 3 from fun h => h3 h.2), hz]

theorem paperTwistedMellin_eq_mellin (B : ℝ) (s : ℂ) :
    paperTwistedMellin B s = mellin (paperTwistedWeight B) s := by
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) * paperTwistedWeight B u
  have hSmall : (∫ u in Ioo (0 : ℝ) 3, f u) = paperTwistedMellin B s := by
    rw [paperTwistedMellin, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u _
    simp only [f, paperTwistedWeight, mul_comm]
  rw [← hSmall]
  change (∫ u in Ioo (0 : ℝ) 3, f u) = ∫ u in Ioi (0 : ℝ), f u
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  by_cases h0 : 0 < u
  · by_cases h3 : u < 3
    · simp [h0, h3]
    · have hz : f u = 0 := by
        dsimp [f, paperTwistedWeight]
        rw [paperWeight_zero_right (le_of_not_gt h3)]
        simp
      simp [h0, h3, hz]
  · simp [h0]

def paperTwistedMellinPhysical (sigma B v : ℝ) : ℂ :=
  Real.exp (-sigma * v) • paperTwistedWeight B (Real.exp (-v))

def paperWeightSlope (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) (1 / 4 : ℝ) then 4 else
    if u ∈ Ioo (2 : ℝ) 3 then -1 else 0

def paperTwistedDerivativeWeight (sigma B u : ℝ) : ℂ :=
  -((((sigma * paperWeight u + u * paperWeightSlope u : ℝ) : ℂ)) +
    paperTwistFrequency B * (u : ℂ) * (paperWeight u : ℂ)) * paperTwist B u

def paperTwistedMellinPhysicalDerivative (sigma B v : ℝ) : ℂ :=
  Real.exp (-sigma * v) • paperTwistedDerivativeWeight sigma B (Real.exp (-v))

theorem paperTwistedMellin_eq_fourier (B sigma t : ℝ) :
    paperTwistedMellin B ((sigma : ℂ) + (t : ℂ) * I) =
      𝓕 (paperTwistedMellinPhysical sigma B) (t / (2 * Real.pi)) := by
  rw [paperTwistedMellin_eq_mellin, mellin_eq_fourier]
  have hRe : ((sigma : ℂ) + (t : ℂ) * I).re = sigma := by norm_num
  have hIm : ((sigma : ℂ) + (t : ℂ) * I).im = t := by norm_num
  rw [hRe, hIm]
  rfl

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperTwist_hasDerivAt
#print axioms GoldbachAudit.PaperA.paperTwist_hasDerivAt
#check GoldbachAudit.PaperA.affineTwistMellin_integration_by_parts
#print axioms GoldbachAudit.PaperA.affineTwistMellin_integration_by_parts
#check GoldbachAudit.PaperA.paperTwistedMellin_integration_by_parts
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_integration_by_parts
#check GoldbachAudit.PaperA.norm_paperTwist
#print axioms GoldbachAudit.PaperA.norm_paperTwist
#check GoldbachAudit.PaperA.paperTwistedMellin_mellinConvergent
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_mellinConvergent
#check GoldbachAudit.PaperA.paperTwistedMellin_eq_mellin
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_eq_mellin
#check GoldbachAudit.PaperA.paperTwistedMellin_eq_fourier
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_eq_fourier
