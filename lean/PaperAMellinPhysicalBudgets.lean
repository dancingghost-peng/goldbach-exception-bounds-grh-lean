import PaperAMellinPhysicalNorms

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Real Filter
open scoped ENNReal

namespace GoldbachAudit.PaperA

theorem paper_physical_square_integrable {f : ℝ → ℂ} (hf : MemLp f 2) :
    Integrable (fun v : ℝ => ‖f v‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

theorem paperTwistedMellinPhysicalSlope_square_integral_le_nine
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    (∫ v : ℝ, ‖paperTwistedMellinPhysicalSlope sigma B v‖ ^ 2) ≤ 9 := by
  have hf : MemLp (paperTwistedMellinPhysicalSlope sigma B) 2 := by
    simpa only [pow_zero, one_smul] using paperTwistedMellinPhysicalSlope_weighted_memLp_two hs0 hs1 B 0
  calc
    _ ≤ ∫ v : ℝ, paperNegativeSlopeMass v + paperPositiveExpMoment 0 (1 / 2) v :=
      integral_mono (paper_physical_square_integrable hf)
        (paperNegativeSlopeMass_integrable.add (paperPositiveExpMoment_integrable 0 (by norm_num)))
        (paperTwistedMellinPhysicalSlope_sq_le_majorant hs0 hs1 B)
    _ ≤ 9 := by
      rw [integral_add paperNegativeSlopeMass_integrable (paperPositiveExpMoment_integrable 0 (by norm_num)),
        paperNegativeSlopeMass_integral, paperPositiveExpMoment_integral 0 (by norm_num)]
      norm_num

theorem paperTwistedMellinPhysicalSlope_moment_square_integral_le_sixteen
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    (∫ v : ℝ, ‖(v : ℂ) * paperTwistedMellinPhysicalSlope sigma B v‖ ^ 2) ≤ 16 := by
  have hf : MemLp (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysicalSlope sigma B v) 2 := by
    simpa only [pow_one, Complex.real_smul] using paperTwistedMellinPhysicalSlope_weighted_memLp_two hs0 hs1 B 1
  calc
    _ ≤ ∫ v : ℝ, Real.log 3 ^ 2 * paperNegativeSlopeMass v + 16 * paperPositiveExpMoment 2 (5 / 2) v :=
      integral_mono (paper_physical_square_integrable hf)
        ((paperNegativeSlopeMass_integrable.const_mul _).add ((paperPositiveExpMoment_integrable 2 (by norm_num)).const_mul 16))
        (paperTwistedMellinPhysicalSlope_moment_sq_le_majorant hs0 hs1 B)
    _ ≤ 16 := by
      rw [integral_add (paperNegativeSlopeMass_integrable.const_mul _) ((paperPositiveExpMoment_integrable 2 (by norm_num)).const_mul 16),
        integral_const_mul, integral_const_mul, paperNegativeSlopeMass_integral,
        paperPositiveExpMoment_integral 2 (by norm_num)]
      have hLog0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hLog := paper_log_three_lt_eleven_tenths
      norm_num
      nlinarith

theorem paperTwistedMellinPhysicalPhase_square_integral_le
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    (∫ v : ℝ, ‖paperTwistedMellinPhysicalPhase sigma B v‖ ^ 2) ≤ (11 / 5 : ℝ) ^ 2 := by
  have hf : MemLp (paperTwistedMellinPhysicalPhase sigma B) 2 := by
    simpa only [pow_zero, one_smul] using paperTwistedMellinPhysicalPhase_weighted_memLp_two hs0 hs1 B 0
  calc
    _ ≤ ∫ v : ℝ, paperNegativePhaseMass v + paperPositiveExpMoment 0 (5 / 2) v :=
      integral_mono (paper_physical_square_integrable hf)
        (paperNegativePhaseMass_integrable.add (paperPositiveExpMoment_integrable 0 (by norm_num)))
        (paperTwistedMellinPhysicalPhase_sq_le_majorant hs0 hs1 B)
    _ ≤ _ := by
      rw [integral_add paperNegativePhaseMass_integrable (paperPositiveExpMoment_integrable 0 (by norm_num)),
        paperNegativePhaseMass_integral, paperPositiveExpMoment_integral 0 (by norm_num)]
      norm_num

theorem paperTwistedMellinPhysicalPhase_moment_square_integral_le
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    (∫ v : ℝ, ‖(v : ℂ) * paperTwistedMellinPhysicalPhase sigma B v‖ ^ 2) ≤ (9 / 4 : ℝ) ^ 2 := by
  have hf : MemLp (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysicalPhase sigma B v) 2 := by
    simpa only [pow_one, Complex.real_smul] using paperTwistedMellinPhysicalPhase_weighted_memLp_two hs0 hs1 B 1
  calc
    _ ≤ ∫ v : ℝ, Real.log 3 ^ 2 * paperNegativePhaseMass v + paperPositiveExpMoment 2 (5 / 2) v :=
      integral_mono (paper_physical_square_integrable hf)
        ((paperNegativePhaseMass_integrable.const_mul _).add (paperPositiveExpMoment_integrable 2 (by norm_num)))
        (paperTwistedMellinPhysicalPhase_moment_sq_le_majorant hs0 hs1 B)
    _ ≤ _ := by
      rw [integral_add (paperNegativePhaseMass_integrable.const_mul _) (paperPositiveExpMoment_integrable 2 (by norm_num)),
        integral_const_mul, paperNegativePhaseMass_integral,
        paperPositiveExpMoment_integral 2 (by norm_num)]
      have hLog0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hLog := paper_log_three_lt_eleven_tenths
      norm_num
      nlinarith

theorem paper_lpNorm_two_sq {f : ℝ → ℂ} (hf : MemLp f 2) :
    lpNorm f 2 volume ^ 2 = ∫ v : ℝ, ‖f v‖ ^ 2 := by
  have h := lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num) hf.aestronglyMeasurable
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

theorem paper_lpNorm_two_le_of_integral {f : ℝ → ℂ} (hf : MemLp f 2)
    {C : ℝ} (hC : 0 ≤ C) (hIntegral : (∫ v : ℝ, ‖f v‖ ^ 2) ≤ C ^ 2) :
    lpNorm f 2 volume ≤ C := by
  have hSq := paper_lpNorm_two_sq hf
  have hn := lpNorm_nonneg (f := f) (p := 2) (μ := volume)
  nlinarith

theorem paper_lpNorm_linear_three_le {f g h : ℝ → ℂ}
    (hf : MemLp f 2) (hg : MemLp g 2) (_hh : MemLp h 2) (c d : ℂ) :
    lpNorm (fun v => c * f v - g v - d * h v) 2 volume ≤
      ‖c‖ * lpNorm f 2 volume + lpNorm g 2 volume + ‖d‖ * lpNorm h 2 volume := by
  have hc : lpNorm (fun v => c * f v) 2 volume = ‖c‖ * lpNorm f 2 volume := by
    simpa only [Pi.smul_def, smul_eq_mul, coe_nnnorm] using (lpNorm_const_smul c f volume (p := 2))
  have hd : lpNorm (fun v => d * h v) 2 volume = ‖d‖ * lpNorm h 2 volume := by
    simpa only [Pi.smul_def, smul_eq_mul, coe_nnnorm] using (lpNorm_const_smul d h volume (p := 2))
  have hOne := lpNorm_sub_le ((hf.const_mul c).sub hg) (g := fun v => d * h v) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hTwo := lpNorm_sub_le (hf.const_mul c) (g := g) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [hc] at hTwo
  rw [hd] at hOne
  exact hOne.trans (by linarith)

theorem paperTwistFrequency_norm (B : ℝ) : ‖paperTwistFrequency B‖ = 2 * Real.pi * |B| := by
  rw [paperTwistFrequency, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num

theorem paperTwistedMellinPhysical_lpNorm_le_two
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    lpNorm (paperTwistedMellinPhysical sigma B) 2 volume ≤ 2 :=
  paper_lpNorm_two_le_of_integral (paperTwistedMellinPhysical_memLp_two hs0 hs1 B)
    (by norm_num) (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using paperTwistedMellinPhysical_square_integral_le_four hs0 hs1 B)

theorem paperTwistedMellinPhysical_moment_lpNorm_le_two
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    lpNorm (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysical sigma B v) 2 volume ≤ 2 :=
  paper_lpNorm_two_le_of_integral (paperTwistedMellinPhysical_moment_memLp_two hs0 hs1 B)
    (by norm_num) (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using paperTwistedMellinPhysical_moment_square_integral_le_four hs0 hs1 B)

theorem paperTwistedMellinPhysicalDerivative_weighted_lpNorm_le
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m : ℕ) {Cg Cs Cp : ℝ}
    (hg : lpNorm (fun v : ℝ => v ^ m • paperTwistedMellinPhysical sigma B v) 2 volume ≤ Cg)
    (hs : lpNorm (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalSlope sigma B v) 2 volume ≤ Cs)
    (hp : lpNorm (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalPhase sigma B v) 2 volume ≤ Cp) :
    lpNorm (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalDerivative sigma B v) 2 volume ≤
      sigma * Cg + Cs + (2 * Real.pi * |B|) * Cp := by
  rw [paperTwistedMellinPhysicalDerivative_weighted_eq]
  have hσ : 0 ≤ sigma := by linarith
  calc
    _ ≤ ‖-(sigma : ℂ)‖ * lpNorm (fun v : ℝ => v ^ m • paperTwistedMellinPhysical sigma B v) 2 volume +
        lpNorm (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalSlope sigma B v) 2 volume +
        ‖paperTwistFrequency B‖ * lpNorm (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalPhase sigma B v) 2 volume :=
      paper_lpNorm_linear_three_le (paperTwistedMellinPhysical_weighted_memLp_two hs0 hs1 B m)
        (paperTwistedMellinPhysicalSlope_weighted_memLp_two hs0 hs1 B m)
        (paperTwistedMellinPhysicalPhase_weighted_memLp_two hs0 hs1 B m) _ _
    _ ≤ _ := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ, paperTwistFrequency_norm]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg hσ) hs)
        (mul_le_mul_of_nonneg_left hp (by positivity))

theorem paperTwistedMellinPhysicalDerivative_lpNorm_le
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    lpNorm (paperTwistedMellinPhysicalDerivative sigma B) 2 volume ≤ 14 * (1 + |B|) := by
  have hg : lpNorm (fun v : ℝ => v ^ 0 • paperTwistedMellinPhysical sigma B v) 2 volume ≤ 2 := by
    simpa only [pow_zero, one_smul] using paperTwistedMellinPhysical_lpNorm_le_two hs0 hs1 B
  have hs : lpNorm (fun v : ℝ => v ^ 0 • paperTwistedMellinPhysicalSlope sigma B v) 2 volume ≤ 3 := by
    have hf : MemLp (paperTwistedMellinPhysicalSlope sigma B) 2 := by
      simpa only [pow_zero, one_smul] using paperTwistedMellinPhysicalSlope_weighted_memLp_two hs0 hs1 B 0
    have hInt : (∫ v : ℝ, ‖paperTwistedMellinPhysicalSlope sigma B v‖ ^ 2) ≤ (3 : ℝ) ^ 2 := by
      simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using paperTwistedMellinPhysicalSlope_square_integral_le_nine hs0 hs1 B
    simpa only [pow_zero, one_smul] using paper_lpNorm_two_le_of_integral hf (by norm_num) hInt
  have hp : lpNorm (fun v : ℝ => v ^ 0 • paperTwistedMellinPhysicalPhase sigma B v) 2 volume ≤ 11 / 5 := by
    have hf : MemLp (paperTwistedMellinPhysicalPhase sigma B) 2 := by
      simpa only [pow_zero, one_smul] using paperTwistedMellinPhysicalPhase_weighted_memLp_two hs0 hs1 B 0
    simpa only [pow_zero, one_smul] using paper_lpNorm_two_le_of_integral hf (by norm_num)
      (paperTwistedMellinPhysicalPhase_square_integral_le hs0 hs1 B)
  have h := paperTwistedMellinPhysicalDerivative_weighted_lpNorm_le hs0 hs1 B 0 hg hs hp
  simp only [pow_zero, one_smul] at h
  have hπ : (2 * Real.pi) * (11 / 5 : ℝ) ≤ 14 := by nlinarith [Real.pi_lt_d2]
  nlinarith [mul_le_mul_of_nonneg_right hπ (abs_nonneg B)]

theorem paperTwistedMellinPhysicalDerivative_moment_lpNorm_le
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    lpNorm (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysicalDerivative sigma B v) 2 volume ≤
      5 + 15 * |B| := by
  have hg : lpNorm (fun v : ℝ => v ^ 1 • paperTwistedMellinPhysical sigma B v) 2 volume ≤ 2 := by
    simpa only [pow_one, Complex.real_smul] using paperTwistedMellinPhysical_moment_lpNorm_le_two hs0 hs1 B
  have hs : lpNorm (fun v : ℝ => v ^ 1 • paperTwistedMellinPhysicalSlope sigma B v) 2 volume ≤ 4 := by
    have hf : MemLp (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysicalSlope sigma B v) 2 := by
      simpa only [pow_one, Complex.real_smul] using paperTwistedMellinPhysicalSlope_weighted_memLp_two hs0 hs1 B 1
    have hInt : (∫ v : ℝ, ‖(v : ℂ) * paperTwistedMellinPhysicalSlope sigma B v‖ ^ 2) ≤ (4 : ℝ) ^ 2 := by
      simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using paperTwistedMellinPhysicalSlope_moment_square_integral_le_sixteen hs0 hs1 B
    simpa only [pow_one, Complex.real_smul] using paper_lpNorm_two_le_of_integral hf (by norm_num) hInt
  have hp : lpNorm (fun v : ℝ => v ^ 1 • paperTwistedMellinPhysicalPhase sigma B v) 2 volume ≤ 9 / 4 := by
    have hf : MemLp (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysicalPhase sigma B v) 2 := by
      simpa only [pow_one, Complex.real_smul] using paperTwistedMellinPhysicalPhase_weighted_memLp_two hs0 hs1 B 1
    simpa only [pow_one, Complex.real_smul] using paper_lpNorm_two_le_of_integral hf (by norm_num)
      (paperTwistedMellinPhysicalPhase_moment_square_integral_le hs0 hs1 B)
  have h := paperTwistedMellinPhysicalDerivative_weighted_lpNorm_le hs0 hs1 B 1 hg hs hp
  simp only [pow_one, Complex.real_smul] at h
  have hπ : (2 * Real.pi) * (9 / 4 : ℝ) ≤ 15 := by nlinarith [Real.pi_lt_d2]
  nlinarith [mul_le_mul_of_nonneg_right hπ (abs_nonneg B)]

theorem paperTwistedMellinPhysicalMomentDerivative_lpNorm_le
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    lpNorm (paperTwistedMellinPhysicalMomentDerivative sigma B) 2 volume ≤ 15 * (1 + |B|) := by
  have h := lpNorm_add_le (paperTwistedMellinPhysical_memLp_two hs0 hs1 B)
    (g := fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysicalDerivative sigma B v) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hg := paperTwistedMellinPhysical_lpNorm_le_two hs0 hs1 B
  have hh := paperTwistedMellinPhysicalDerivative_moment_lpNorm_le hs0 hs1 B
  change lpNorm (paperTwistedMellinPhysicalMomentDerivative sigma B) 2 volume ≤ _ at h
  linarith

theorem paperTwistedMellinPhysicalDerivative_square_integral_le
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    (∫ v : ℝ, ‖paperTwistedMellinPhysicalDerivative sigma B v‖ ^ 2) ≤ 196 * (1 + |B|) ^ 2 := by
  rw [← paper_lpNorm_two_sq (paperTwistedMellinPhysicalDerivative_memLp_two hs0 hs1 B)]
  have h := paperTwistedMellinPhysicalDerivative_lpNorm_le hs0 hs1 B
  have hPow := pow_le_pow_left₀ (lpNorm_nonneg (f := paperTwistedMellinPhysicalDerivative sigma B) (p := 2) (μ := volume)) h 2
  nlinarith

theorem paperTwistedMellinPhysicalMomentDerivative_square_integral_le
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    (∫ v : ℝ, ‖paperTwistedMellinPhysicalMomentDerivative sigma B v‖ ^ 2) ≤ 225 * (1 + |B|) ^ 2 := by
  rw [← paper_lpNorm_two_sq (paperTwistedMellinPhysicalMomentDerivative_memLp_two hs0 hs1 B)]
  have h := paperTwistedMellinPhysicalMomentDerivative_lpNorm_le hs0 hs1 B
  have hPow := pow_le_pow_left₀ (lpNorm_nonneg (f := paperTwistedMellinPhysicalMomentDerivative sigma B) (p := 2) (μ := volume)) h 2
  nlinarith

end GoldbachAudit.PaperA
