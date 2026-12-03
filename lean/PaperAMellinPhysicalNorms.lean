import PaperAMellinPhysicalBase
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Real Filter

namespace GoldbachAudit.PaperA

theorem paperPhysical_exp_sq_le_positive {sigma v : ℝ}
    (hs : 1 / 4 ≤ sigma) (hv : 0 ≤ v) :
    Real.exp (-2 * sigma * v) ≤ Real.exp (-v / 2) :=
  Real.exp_le_exp.mpr (by nlinarith)

theorem paperPhysical_exp_sq_le_negative {sigma v : ℝ}
    (hs : sigma ≤ 1 / 2) (hv : v ≤ 0) :
    Real.exp (-2 * sigma * v) ≤ Real.exp (-v) :=
  Real.exp_le_exp.mpr (by nlinarith)

theorem paperPhysical_exp_sq_le_three {sigma v : ℝ}
    (hs : sigma ≤ 1 / 2) (hv : v ≤ 0) (hLow : -Real.log 3 ≤ v) :
    Real.exp (-2 * sigma * v) ≤ 3 := by
  calc
    _ ≤ Real.exp (-v) := paperPhysical_exp_sq_le_negative hs hv
    _ ≤ Real.exp (Real.log 3) := Real.exp_le_exp.mpr (by linarith)
    _ = 3 := Real.exp_log (by norm_num)

theorem paperPhysical_exp_five_halves (v : ℝ) :
    Real.exp (-v / 2) * Real.exp (-v) ^ 2 = Real.exp (-(5 / 2 : ℝ) * v) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem paperPhysical_exp_three (v : ℝ) :
    Real.exp (-v) * Real.exp (-v) ^ 2 = Real.exp (-3 * v) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem paperPhysical_exp_lt_three_of_low {v : ℝ} (hLow : -Real.log 3 ≤ v) :
    Real.exp (-v) ≤ 3 := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  exact Real.exp_le_exp.mpr (by linarith)

theorem paperPhysical_weight_zero_of_low {v : ℝ} (hLow : v < -Real.log 3) :
    paperWeight (Real.exp (-v)) = 0 := by
  apply paperWeight_zero_right
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  exact Real.exp_le_exp.mpr (by linarith)

theorem paperTwistedMellinPhysical_norm_sq (sigma B v : ℝ) :
    ‖paperTwistedMellinPhysical sigma B v‖ ^ 2 =
      Real.exp (-2 * sigma * v) * paperWeight (Real.exp (-v)) ^ 2 :=
  paperMellinPhysicalOfWeight_norm_sq paperWeight sigma B v

theorem paperTwistedMellinPhysical_sq_le_majorant
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B v : ℝ) :
    ‖paperTwistedMellinPhysical sigma B v‖ ^ 2 ≤
      paperNegativeMass v + paperPositiveExpMoment 0 (1 / 2) v := by
  rw [paperTwistedMellinPhysical_norm_sq]
  have hw := paperWeight_le_one (Real.exp (-v))
  have hw0 := paperWeight_nonneg (Real.exp (-v))
  have hw2 : paperWeight (Real.exp (-v)) ^ 2 ≤ 1 := by nlinarith
  by_cases hv : v ≤ 0
  · have hPos : v ∉ Ioi (0 : ℝ) := not_lt.mpr hv
    simp only [paperPositiveExpMoment, indicator_of_notMem hPos, add_zero]
    by_cases hLow : -Real.log 3 ≤ v
    · rw [paperNegativeMass, indicator_of_mem (show v ∈ Icc (-Real.log 3) 0 from ⟨hLow, hv⟩)]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le hw2).trans
        (paperPhysical_exp_sq_le_negative hs1 hv)
    · rw [paperPhysical_weight_zero_of_low (lt_of_not_ge hLow)]
      have hOut : v ∉ Icc (-Real.log 3) 0 := fun h => hLow h.1
      simp [paperNegativeMass, indicator_of_notMem hOut]
  · have hv0 : 0 ≤ v := (lt_of_not_ge hv).le
    have hOut : v ∉ Icc (-Real.log 3) 0 := fun h => hv h.2
    rw [paperNegativeMass, indicator_of_notMem hOut,
      paperPositiveExpMoment, indicator_of_mem (show v ∈ Ioi (0 : ℝ) from lt_of_not_ge hv)]
    simp only [pow_zero, one_mul, zero_add]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hw2).trans
      (by
        rw [show -(1 / 2 : ℝ) * v = -v / 2 by ring]
        exact paperPhysical_exp_sq_le_positive hs0 hv0)

theorem paperTwistedMellinPhysical_moment_sq_le_majorant
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B v : ℝ) :
    ‖(v : ℂ) * paperTwistedMellinPhysical sigma B v‖ ^ 2 ≤
      paperNegativeLogMass v + 16 * paperPositiveExpMoment 2 (5 / 2) v := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    paperTwistedMellinPhysical_norm_sq]
  have hw := paperWeight_le_one (Real.exp (-v))
  have hw0 := paperWeight_nonneg (Real.exp (-v))
  have hw2 : paperWeight (Real.exp (-v)) ^ 2 ≤ 1 := by nlinarith
  by_cases hv : v ≤ 0
  · have hPos : v ∉ Ioi (0 : ℝ) := not_lt.mpr hv
    simp only [paperPositiveExpMoment, indicator_of_notMem hPos, mul_zero, add_zero]
    by_cases hLow : -Real.log 3 ≤ v
    · rw [paperNegativeLogMass, indicator_of_mem (show v ∈ Icc (-Real.log 3) 0 from ⟨hLow, hv⟩)]
      have hE := paperPhysical_exp_sq_le_three hs1 hv hLow
      have hMul := mul_le_mul hE hw2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith [mul_le_mul_of_nonneg_left hMul (sq_nonneg v)]
    · rw [paperPhysical_weight_zero_of_low (lt_of_not_ge hLow)]
      have hOut : v ∉ Icc (-Real.log 3) 0 := fun h => hLow h.1
      simp [paperNegativeLogMass, indicator_of_notMem hOut]
  · have hv0 : 0 ≤ v := (lt_of_not_ge hv).le
    have hOut : v ∉ Icc (-Real.log 3) 0 := fun h => hv h.2
    rw [paperNegativeLogMass, indicator_of_notMem hOut,
      paperPositiveExpMoment, indicator_of_mem (show v ∈ Ioi (0 : ℝ) from lt_of_not_ge hv), zero_add]
    have hW := paperWeight_le_four_mul (Real.exp_pos (-v)).le
    have hW2 : paperWeight (Real.exp (-v)) ^ 2 ≤ 16 * Real.exp (-v) ^ 2 := by nlinarith
    have hE := paperPhysical_exp_sq_le_positive hs0 hv0
    have hMul := mul_le_mul hE hW2 (sq_nonneg _) (Real.exp_pos (-v / 2)).le
    have hExp := paperPhysical_exp_five_halves v
    nlinarith [mul_le_mul_of_nonneg_left hMul (sq_nonneg v)]

theorem paperTwistedMellinPhysical_square_integral_le_four
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    (∫ v : ℝ, ‖paperTwistedMellinPhysical sigma B v‖ ^ 2) ≤ 4 := by
  have hInt := (memLp_two_iff_integrable_sq_norm
    (paperTwistedMellinPhysical_memLp_two hs0 hs1 B).aestronglyMeasurable).mp
      (paperTwistedMellinPhysical_memLp_two hs0 hs1 B)
  calc
    _ ≤ ∫ v : ℝ, paperNegativeMass v + paperPositiveExpMoment 0 (1 / 2) v :=
      integral_mono hInt (paperNegativeMass_integrable.add
        (paperPositiveExpMoment_integrable 0 (by norm_num)))
        (paperTwistedMellinPhysical_sq_le_majorant hs0 hs1 B)
    _ = 4 := by
      rw [integral_add paperNegativeMass_integrable (paperPositiveExpMoment_integrable 0 (by norm_num)),
        paperNegativeMass_integral, paperPositiveExpMoment_integral 0 (by norm_num)]
      norm_num

theorem paperTwistedMellinPhysical_moment_square_integral_le_four
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    (∫ v : ℝ, ‖(v : ℂ) * paperTwistedMellinPhysical sigma B v‖ ^ 2) ≤ 4 := by
  have hInt := (memLp_two_iff_integrable_sq_norm
    (paperTwistedMellinPhysical_moment_memLp_two hs0 hs1 B).aestronglyMeasurable).mp
      (paperTwistedMellinPhysical_moment_memLp_two hs0 hs1 B)
  calc
    _ ≤ ∫ v : ℝ, paperNegativeLogMass v + 16 * paperPositiveExpMoment 2 (5 / 2) v :=
      integral_mono hInt (paperNegativeLogMass_integrable.add
        ((paperPositiveExpMoment_integrable 2 (by norm_num)).const_mul 16))
        (paperTwistedMellinPhysical_moment_sq_le_majorant hs0 hs1 B)
    _ ≤ 4 := by
      rw [integral_add paperNegativeLogMass_integrable ((paperPositiveExpMoment_integrable 2 (by norm_num)).const_mul 16),
        integral_const_mul, paperNegativeLogMass_integral,
        paperPositiveExpMoment_integral 2 (by norm_num)]
      have hLog0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hLog := paper_log_three_lt_eleven_tenths
      norm_num
      nlinarith [sq_nonneg (Real.log 3 - 11 / 10)]

theorem paperPositiveExpMoment_nonneg (m : ℕ) (a v : ℝ) :
    0 ≤ paperPositiveExpMoment m a v := by
  unfold paperPositiveExpMoment
  by_cases hv : v ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hv]
    have hv0 : 0 ≤ v := hv.le
    positivity
  · rw [indicator_of_notMem hv]

theorem paperNegativeSlopeMass_nonneg (v : ℝ) : 0 ≤ paperNegativeSlopeMass v := by
  unfold paperNegativeSlopeMass
  by_cases hv : v ∈ Icc (-Real.log 3) (-Real.log 2)
  · rw [indicator_of_mem hv]
    positivity
  · rw [indicator_of_notMem hv]

theorem paperNegativePhaseMass_nonneg (v : ℝ) : 0 ≤ paperNegativePhaseMass v := by
  unfold paperNegativePhaseMass
  apply add_nonneg
  · by_cases hv : v ∈ Icc (-Real.log 2) 0
    · rw [indicator_of_mem hv]
      positivity
    · rw [indicator_of_notMem hv]
  · by_cases hv : v ∈ Icc (-Real.log 3) (-Real.log 2)
    · rw [indicator_of_mem hv]
      positivity
    · rw [indicator_of_notMem hv]

theorem paperMellinSlopeWeight_sq_le_one {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    paperMellinSlopeWeight u ^ 2 ≤ 1 := by
  unfold paperMellinSlopeWeight paperWeightSlope
  have h2 : u ∉ Ioo (2 : ℝ) 3 := by intro h; linarith [h.1]
  rw [ite_eq_right h2]
  split_ifs with h
  · nlinarith [h.2]
  · norm_num

theorem paperTwistedMellinPhysicalSlope_sq_le_majorant
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B v : ℝ) :
    ‖paperTwistedMellinPhysicalSlope sigma B v‖ ^ 2 ≤
      paperNegativeSlopeMass v + paperPositiveExpMoment 0 (1 / 2) v := by
  rw [paperTwistedMellinPhysicalSlope, paperMellinPhysicalOfWeight_norm_sq]
  have hu0 : 0 < Real.exp (-v) := Real.exp_pos _
  by_cases hv : v ≤ 0
  · have hu1 : 1 ≤ Real.exp (-v) := Real.one_le_exp (by linarith)
    have hRise : Real.exp (-v) ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := by intro h; linarith [h.2]
    by_cases hFall : Real.exp (-v) ∈ Ioo (2 : ℝ) 3
    · have hLow : -Real.log 3 ≤ v := by
        have h := Real.log_le_log hu0 hFall.2.le
        rw [Real.log_exp] at h
        linarith
      have hHigh : v ≤ -Real.log 2 := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hFall.1.le
        rw [Real.log_exp] at h
        linarith
      have hSlope : paperMellinSlopeWeight (Real.exp (-v)) = -Real.exp (-v) := by
        simp only [paperMellinSlopeWeight, paperWeightSlope, ite_eq_right hRise,
          ite_eq_left hFall, mul_neg_one]
      rw [hSlope, neg_sq]
      have hE := mul_le_mul_of_nonneg_right (paperPhysical_exp_sq_le_negative hs1 hv) (sq_nonneg (Real.exp (-v)))
      rw [paperPhysical_exp_three] at hE
      calc
        _ ≤ Real.exp (-3 * v) := hE
        _ ≤ _ := by
          rw [paperNegativeSlopeMass, indicator_of_mem (show v ∈ Icc (-Real.log 3) (-Real.log 2) from ⟨hLow, hHigh⟩)]
          exact le_add_of_nonneg_right (paperPositiveExpMoment_nonneg _ _ _)
    · have hz : paperMellinSlopeWeight (Real.exp (-v)) = 0 := by
        simp only [paperMellinSlopeWeight, paperWeightSlope, ite_eq_right hRise,
          ite_eq_right hFall, mul_zero]
      rw [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
      exact add_nonneg (paperNegativeSlopeMass_nonneg _) (paperPositiveExpMoment_nonneg _ _ _)
  · have hv0 : 0 ≤ v := (lt_of_not_ge hv).le
    have hu1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hW := paperMellinSlopeWeight_sq_le_one hu0 hu1
    have hE := mul_le_of_le_one_right (Real.exp_pos (-2 * sigma * v)).le hW
    have hPos : v ∈ Ioi (0 : ℝ) := lt_of_not_ge hv
    calc
      _ ≤ Real.exp (-2 * sigma * v) := hE
      _ ≤ Real.exp (-v / 2) := paperPhysical_exp_sq_le_positive hs0 hv0
      _ ≤ _ := by
        rw [paperPositiveExpMoment, indicator_of_mem hPos]
        simp only [pow_zero, one_mul]
        rw [show -(1 / 2 : ℝ) * v = -v / 2 by ring]
        exact le_add_of_nonneg_left (paperNegativeSlopeMass_nonneg v)

theorem paperTwistedMellinPhysicalSlope_moment_sq_le_majorant
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B v : ℝ) :
    ‖(v : ℂ) * paperTwistedMellinPhysicalSlope sigma B v‖ ^ 2 ≤
      Real.log 3 ^ 2 * paperNegativeSlopeMass v + 16 * paperPositiveExpMoment 2 (5 / 2) v := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  by_cases hv : v ≤ 0
  · have hBase := paperTwistedMellinPhysicalSlope_sq_le_majorant hs0 hs1 B v
    have hNot : v ∉ Ioi (0 : ℝ) := not_lt.mpr hv
    simp only [paperPositiveExpMoment, indicator_of_notMem hNot, add_zero] at hBase
    by_cases hSupp : v ∈ Icc (-Real.log 3) (-Real.log 2)
    · have hLog0 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
      have hVSq : v ^ 2 ≤ Real.log 3 ^ 2 := by nlinarith [hSupp.1]
      calc
        _ ≤ v ^ 2 * paperNegativeSlopeMass v := mul_le_mul_of_nonneg_left hBase (sq_nonneg v)
        _ ≤ Real.log 3 ^ 2 * paperNegativeSlopeMass v :=
          mul_le_mul_of_nonneg_right hVSq (paperNegativeSlopeMass_nonneg _)
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by norm_num) (paperPositiveExpMoment_nonneg 2 (5 / 2) v))
    · have hz : paperNegativeSlopeMass v = 0 := indicator_of_notMem hSupp _
      rw [hz] at hBase
      have hZero : ‖paperTwistedMellinPhysicalSlope sigma B v‖ ^ 2 = 0 := le_antisymm hBase (sq_nonneg _)
      rw [hZero, mul_zero]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (paperNegativeSlopeMass_nonneg _))
        (mul_nonneg (by norm_num) (paperPositiveExpMoment_nonneg 2 (5 / 2) v))
  · have hv0 : 0 ≤ v := (lt_of_not_ge hv).le
    have hu0 := Real.exp_pos (-v)
    have hu1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hW := paperMellinSlopeWeight_abs_le_four_mul hu0 hu1
    have hW2 : paperMellinSlopeWeight (Real.exp (-v)) ^ 2 ≤ 16 * Real.exp (-v) ^ 2 := by
      have hPow := pow_le_pow_left₀ (abs_nonneg (paperMellinSlopeWeight (Real.exp (-v)))) hW 2
      simpa only [sq_abs, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] using hPow
    rw [paperTwistedMellinPhysicalSlope, paperMellinPhysicalOfWeight_norm_sq]
    have hE := paperPhysical_exp_sq_le_positive hs0 hv0
    have hMul := mul_le_mul hE hW2 (sq_nonneg _) (Real.exp_pos (-v / 2)).le
    have hExp := paperPhysical_exp_five_halves v
    have hProd : v ^ 2 * (Real.exp (-2 * sigma * v) * paperMellinSlopeWeight (Real.exp (-v)) ^ 2) ≤
        16 * (v ^ 2 * Real.exp (-(5 / 2 : ℝ) * v)) := by
      nlinarith [mul_le_mul_of_nonneg_left hMul (sq_nonneg v)]
    calc
      _ ≤ 16 * (v ^ 2 * Real.exp (-(5 / 2 : ℝ) * v)) := hProd
      _ ≤ _ := by
        rw [paperPositiveExpMoment, indicator_of_mem (show v ∈ Ioi (0 : ℝ) from lt_of_not_ge hv)]
        exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (paperNegativeSlopeMass_nonneg _))

theorem paperTwistedMellinPhysicalPhase_sq_le_majorant
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B v : ℝ) :
    ‖paperTwistedMellinPhysicalPhase sigma B v‖ ^ 2 ≤
      paperNegativePhaseMass v + paperPositiveExpMoment 0 (5 / 2) v := by
  rw [paperTwistedMellinPhysicalPhase, paperMellinPhysicalOfWeight_norm_sq]
  have hu0 : 0 < Real.exp (-v) := Real.exp_pos _
  have hW := paperMellinPhaseWeight_abs_le_mul hu0
  have hW2 : paperMellinPhaseWeight (Real.exp (-v)) ^ 2 ≤ Real.exp (-v) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (paperMellinPhaseWeight (Real.exp (-v)))) hW 2
  by_cases hv : v ≤ 0
  · have hNot : v ∉ Ioi (0 : ℝ) := not_lt.mpr hv
    simp only [paperPositiveExpMoment, indicator_of_notMem hNot, add_zero]
    by_cases hLow : -Real.log 3 ≤ v
    · have hE := paperPhysical_exp_sq_le_negative hs1 hv
      by_cases hMid : -Real.log 2 ≤ v
      · have hBound := mul_le_mul hE hW2 (sq_nonneg _) (Real.exp_pos (-v)).le
        rw [paperPhysical_exp_three] at hBound
        calc
          _ ≤ Real.exp (-3 * v) := hBound
          _ ≤ paperNegativePhaseMass v := by
            unfold paperNegativePhaseMass
            rw [indicator_of_mem (show v ∈ Icc (-Real.log 2) 0 from ⟨hMid, hv⟩)]
            apply le_add_of_nonneg_right
            by_cases h : v ∈ Icc (-Real.log 3) (-Real.log 2)
            · rw [indicator_of_mem h]
              positivity
            · rw [indicator_of_notMem h]
      · have hu2 : 2 ≤ Real.exp (-v) := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          exact Real.exp_le_exp.mpr (by linarith)
        have hu3 := paperPhysical_exp_lt_three_of_low hLow
        have hWeight := paperWeight_falling hu2 hu3
        have hPhase : paperMellinPhaseWeight (Real.exp (-v)) = Real.exp (-v) * (3 - Real.exp (-v)) := by
          rw [paperMellinPhaseWeight, hWeight]
        rw [hPhase, mul_pow]
        have hBound := mul_le_mul_of_nonneg_right hE
          (mul_nonneg (sq_nonneg (Real.exp (-v))) (sq_nonneg (3 - Real.exp (-v))))
        have he : Real.exp (-v) * (Real.exp (-v) ^ 2 * (3 - Real.exp (-v)) ^ 2) =
            Real.exp (-3 * v) * (3 - Real.exp (-v)) ^ 2 := by
          rw [← mul_assoc, paperPhysical_exp_three]
        rw [he] at hBound
        calc
          _ ≤ Real.exp (-3 * v) * (3 - Real.exp (-v)) ^ 2 := hBound
          _ ≤ paperNegativePhaseMass v := by
            unfold paperNegativePhaseMass
            rw [indicator_of_mem (show v ∈ Icc (-Real.log 3) (-Real.log 2) from ⟨hLow, (lt_of_not_ge hMid).le⟩)]
            apply le_add_of_nonneg_left
            by_cases h : v ∈ Icc (-Real.log 2) 0
            · rw [indicator_of_mem h]
              positivity
            · rw [indicator_of_notMem h]
    · have hz : paperMellinPhaseWeight (Real.exp (-v)) = 0 := by
        rw [paperMellinPhaseWeight, paperPhysical_weight_zero_of_low (lt_of_not_ge hLow), mul_zero]
      rw [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
      exact paperNegativePhaseMass_nonneg _
  · have hv0 : 0 ≤ v := (lt_of_not_ge hv).le
    have hE := paperPhysical_exp_sq_le_positive hs0 hv0
    have hBound := mul_le_mul hE hW2 (sq_nonneg _) (Real.exp_pos (-v / 2)).le
    rw [paperPhysical_exp_five_halves] at hBound
    calc
      _ ≤ Real.exp (-(5 / 2 : ℝ) * v) := hBound
      _ ≤ _ := by
        rw [paperPositiveExpMoment, indicator_of_mem (show v ∈ Ioi (0 : ℝ) from lt_of_not_ge hv)]
        simp only [pow_zero, one_mul]
        exact le_add_of_nonneg_left (paperNegativePhaseMass_nonneg _)

theorem paperNegativePhaseMass_zero_of_pos {v : ℝ} (hv : 0 < v) : paperNegativePhaseMass v = 0 := by
  have h1 : v ∉ Icc (-Real.log 2) 0 := by intro h; linarith [h.2]
  have h2 : v ∉ Icc (-Real.log 3) (-Real.log 2) := by
    intro h
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith [h.2]
  simp only [paperNegativePhaseMass, indicator_of_notMem h1, indicator_of_notMem h2, zero_add]

theorem paperTwistedMellinPhysicalPhase_moment_sq_le_majorant
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B v : ℝ) :
    ‖(v : ℂ) * paperTwistedMellinPhysicalPhase sigma B v‖ ^ 2 ≤
      Real.log 3 ^ 2 * paperNegativePhaseMass v + paperPositiveExpMoment 2 (5 / 2) v := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hBase := paperTwistedMellinPhysicalPhase_sq_le_majorant hs0 hs1 B v
  by_cases hv : v ≤ 0
  · have hNot : v ∉ Ioi (0 : ℝ) := not_lt.mpr hv
    simp only [paperPositiveExpMoment, indicator_of_notMem hNot, add_zero] at hBase ⊢
    by_cases hLow : -Real.log 3 ≤ v
    · have hLog0 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
      have hVSq : v ^ 2 ≤ Real.log 3 ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left hBase (sq_nonneg v)).trans
        (mul_le_mul_of_nonneg_right hVSq (paperNegativePhaseMass_nonneg _))
    · have hZero : paperTwistedMellinPhysicalPhase sigma B v = 0 := by
        simp [paperTwistedMellinPhysicalPhase, paperMellinPhysicalOfWeight,
          paperMellinPhaseWeight, paperPhysical_weight_zero_of_low (lt_of_not_ge hLow)]
      rw [hZero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
      exact mul_nonneg (sq_nonneg _) (paperNegativePhaseMass_nonneg _)
  · have hvPos : 0 < v := lt_of_not_ge hv
    rw [paperNegativePhaseMass_zero_of_pos hvPos, zero_add] at hBase
    rw [paperNegativePhaseMass_zero_of_pos hvPos, mul_zero, zero_add,
      paperPositiveExpMoment, indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hvPos)]
    simp only [paperPositiveExpMoment, indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hvPos), pow_zero, one_mul] at hBase
    exact mul_le_mul_of_nonneg_left hBase (sq_nonneg v)

end GoldbachAudit.PaperA
