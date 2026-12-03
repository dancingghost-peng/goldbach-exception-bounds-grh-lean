import PaperATwistedMellin

/-! The actual Fourier derivative identity from the three-piece Mellin integration by parts. -/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology FourierTransform

namespace GoldbachAudit.PaperA

def paperTwistedSlopeWeight (B u : ℝ) : ℂ :=
  (u : ℂ) * (paperWeightSlope u : ℂ) * paperTwist B u

theorem paperTwistedSlopeWeight_integrand_eq (B : ℝ) (s : ℂ) (u : ℝ) :
    (Ioi (0 : ℝ)).indicator (fun u =>
      (u : ℂ) ^ (s - 1) * paperTwistedSlopeWeight B u) u =
      (Ioo (0 : ℝ) (1 / 4 : ℝ)).indicator
        (fun u => (4 : ℂ) * (paperTwist B u * (u : ℂ) ^ s)) u -
      (Ioo (2 : ℝ) 3).indicator (fun u => paperTwist B u * (u : ℂ) ^ s) u := by
  by_cases hu : 0 < u
  · have hPower : (u : ℂ) ^ (s - 1) * (u : ℂ) = (u : ℂ) ^ s := by
      simpa only [mul_comm] using mul_cpow_sub_one hu s
    have hRewrite : (u : ℂ) ^ (s - 1) * paperTwistedSlopeWeight B u =
        (paperWeightSlope u : ℂ) * paperTwist B u * (u : ℂ) ^ s := by
      unfold paperTwistedSlopeWeight
      calc
        _ = ((u : ℂ) ^ (s - 1) * (u : ℂ)) * (paperWeightSlope u : ℂ) * paperTwist B u := by ring
        _ = _ := by rw [hPower]; ring
    rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu), hRewrite]
    by_cases hRise : u ∈ Ioo (0 : ℝ) (1 / 4 : ℝ)
    · have hFall : u ∉ Ioo (2 : ℝ) 3 := by intro h; linarith [hRise.2, h.1]
      rw [paperWeightSlope, ite_eq_left hRise, indicator_of_mem hRise, indicator_of_notMem hFall]
      norm_num
      ring
    · by_cases hFall : u ∈ Ioo (2 : ℝ) 3
      · rw [paperWeightSlope, ite_eq_right hRise, ite_eq_left hFall,
          indicator_of_notMem hRise, indicator_of_mem hFall]
        norm_num
      · rw [paperWeightSlope, ite_eq_right hRise, ite_eq_right hFall,
          indicator_of_notMem hRise, indicator_of_notMem hFall]
        norm_num
  · have hRise : u ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := by intro h; exact hu h.1
    have hFall : u ∉ Ioo (2 : ℝ) 3 := by intro h; exact hu (by linarith [h.1])
    simp [hu, hFall]

theorem paperTwistedSlopeWeight_hasMellin {s : ℂ} (hs : 0 < s.re) (B : ℝ) :
    HasMellin (paperTwistedSlopeWeight B) s (paperTwistedSlopeMellin B s) := by
  let f : ℝ → ℂ := fun u => paperTwist B u * (u : ℂ) ^ s
  have hs1 : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have hInterval (a b : ℝ) : IntervalIntegrable f volume a b := by
    simpa only [f, zero_mul, add_zero, one_mul, add_sub_cancel_right] using
      affineTwistMellin_intervalIntegrable hs1 B 1 0 a b
  have hRise : IntegrableOn f (Ioo (0 : ℝ) (1 / 4 : ℝ)) :=
    (hInterval 0 (1 / 4)).1.mono_set Ioo_subset_Ioc_self
  have hFall : IntegrableOn f (Ioo (2 : ℝ) 3) :=
    (hInterval 2 3).1.mono_set Ioo_subset_Ioc_self
  have hRiseFour : IntegrableOn (fun u => (4 : ℂ) * f u)
      (Ioo (0 : ℝ) (1 / 4 : ℝ)) := hRise.const_mul (4 : ℂ)
  have hFirst := hRiseFour.integrable_indicator measurableSet_Ioo
  have hSecond := hFall.integrable_indicator measurableSet_Ioo
  have hEq : (Ioi (0 : ℝ)).indicator (fun u : ℝ =>
      (u : ℂ) ^ (s - 1) * paperTwistedSlopeWeight B u) =
      (fun u => (Ioo (0 : ℝ) (1 / 4 : ℝ)).indicator (fun u => (4 : ℂ) * f u) u -
        (Ioo (2 : ℝ) 3).indicator f u) := by
    funext u
    exact paperTwistedSlopeWeight_integrand_eq B s u
  constructor
  · change IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * paperTwistedSlopeWeight B u) (Ioi 0)
    apply (integrable_indicator_iff measurableSet_Ioi).mp
    rw [hEq]
    exact hFirst.sub hSecond
  · change (∫ u : ℝ in Ioi 0, (u : ℂ) ^ (s - 1) * paperTwistedSlopeWeight B u) = _
    rw [← integral_indicator measurableSet_Ioi, hEq, integral_sub hFirst hSecond,
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      integral_const_mul]
    change (4 : ℂ) * (∫ u in Ioo (0 : ℝ) (1 / 4 : ℝ), f u) -
      (∫ u in Ioo (2 : ℝ) 3, f u) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3)]
    rfl

theorem paperTwistedDerivativeWeight_hasMellin {s : ℂ} (hs : 0 < s.re) (sigma B : ℝ) :
    HasMellin (paperTwistedDerivativeWeight sigma B) s
      ((s - (sigma : ℂ)) * paperTwistedMellin B s) := by
  have hs1 : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have hBase := paperTwistedMellin_mellinConvergent hs B
  have hShift : MellinConvergent (fun u : ℝ => (u : ℂ) • paperTwistedWeight B u) s := by
    have h := (MellinConvergent.cpow_smul (a := (1 : ℂ))).mpr
      (paperTwistedMellin_mellinConvergent hs1 B)
    simpa only [Complex.cpow_one] using h
  have hShiftValue : mellin (fun u : ℝ => (u : ℂ) • paperTwistedWeight B u) s =
      paperTwistedMellin B (s + 1) := by
    rw [paperTwistedMellin_eq_mellin]
    simpa only [Complex.cpow_one] using mellin_cpow_smul (paperTwistedWeight B) s 1
  have hA := hasMellin_const_smul hBase (sigma : ℂ)
  have hB := paperTwistedSlopeWeight_hasMellin hs B
  have hC := hasMellin_const_smul hShift (paperTwistFrequency B)
  have hAB := hasMellin_add hA.1 hB.1
  have hABC := hasMellin_add hAB.1 hC.1
  have hNeg := hasMellin_const_smul hABC.1 (-1 : ℂ)
  have hEq : (fun u : ℝ => (-1 : ℂ) •
      (((sigma : ℂ) • paperTwistedWeight B u + paperTwistedSlopeWeight B u) +
        paperTwistFrequency B • ((u : ℂ) • paperTwistedWeight B u))) =
      paperTwistedDerivativeWeight sigma B := by
    funext u
    unfold paperTwistedDerivativeWeight paperTwistedSlopeWeight paperTwistedWeight
    simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [hEq] at hNeg
  constructor
  · exact hNeg.1
  · have hValue := hNeg.2
    rw [hABC.2, hAB.2, hA.2, hB.2, hC.2, hShiftValue,
      ← paperTwistedMellin_eq_mellin B s] at hValue
    simp only [smul_eq_mul] at hValue
    have hIBP := paperTwistedMellin_integration_by_parts hs B
    calc
      _ = _ := hValue
      _ = _ := by linear_combination -hIBP

theorem paperTwistedPhysical_fourier_derivative {sigma : ℝ} (hSigma : 0 < sigma)
    (B t : ℝ) :
    𝓕 (paperTwistedMellinPhysicalDerivative sigma B) (t / (2 * Real.pi)) =
      ((t : ℂ) * I) * 𝓕 (paperTwistedMellinPhysical sigma B) (t / (2 * Real.pi)) := by
  let s : ℂ := (sigma : ℂ) + (t : ℂ) * I
  have hs : 0 < s.re := by simpa [s] using hSigma
  have hRe : s.re = sigma := by norm_num [s]
  have hIm : s.im = t := by norm_num [s]
  have hNative := mellin_eq_fourier (paperTwistedDerivativeWeight sigma B) (s := s)
  rw [hRe, hIm] at hNative
  change mellin (paperTwistedDerivativeWeight sigma B) s =
    𝓕 (paperTwistedMellinPhysicalDerivative sigma B) (t / (2 * Real.pi)) at hNative
  rw [← hNative, (paperTwistedDerivativeWeight_hasMellin hs sigma B).2,
    paperTwistedMellin_eq_fourier B sigma t]
  congr 1
  dsimp [s]
  ring

theorem paperTwistedPhysical_fourier_derivative_frequency {sigma : ℝ}
    (hSigma : 0 < sigma) (B xi : ℝ) :
    𝓕 (paperTwistedMellinPhysicalDerivative sigma B) xi =
      ((2 * Real.pi * xi : ℝ) : ℂ) * I * 𝓕 (paperTwistedMellinPhysical sigma B) xi := by
  have h := paperTwistedPhysical_fourier_derivative hSigma B (2 * Real.pi * xi)
  have hCancel : 2 * Real.pi * xi / (2 * Real.pi) = xi := by field_simp
  simpa only [hCancel] using h

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperTwistedSlopeWeight_hasMellin
#print axioms GoldbachAudit.PaperA.paperTwistedSlopeWeight_hasMellin
#check GoldbachAudit.PaperA.paperTwistedDerivativeWeight_hasMellin
#print axioms GoldbachAudit.PaperA.paperTwistedDerivativeWeight_hasMellin
#check GoldbachAudit.PaperA.paperTwistedPhysical_fourier_derivative
#print axioms GoldbachAudit.PaperA.paperTwistedPhysical_fourier_derivative
#check GoldbachAudit.PaperA.paperTwistedPhysical_fourier_derivative_frequency
#print axioms GoldbachAudit.PaperA.paperTwistedPhysical_fourier_derivative_frequency
