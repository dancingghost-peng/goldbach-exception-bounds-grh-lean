import PaperATwistedMellin
import PaperAMellinScalarIntegrals

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Real Filter

namespace GoldbachAudit.PaperA

def paperMellinPhysicalOfWeight (f : ℝ → ℝ) (sigma B v : ℝ) : ℂ :=
  Real.exp (-sigma * v) • ((f (Real.exp (-v)) : ℂ) * paperTwist B (Real.exp (-v)))

def paperMellinSlopeWeight (u : ℝ) : ℝ := u * paperWeightSlope u

def paperMellinPhaseWeight (u : ℝ) : ℝ := u * paperWeight u

def paperPhysicalCompactMoment (m : ℕ) (v : ℝ) : ℝ :=
  (Icc (-Real.log 3) 0).indicator (fun v : ℝ => |v| ^ m) v

theorem paperPhysicalCompactMoment_integrable (m : ℕ) :
    Integrable (paperPhysicalCompactMoment m) :=
  (((continuous_abs.pow m).integrableOn_Icc).integrable_indicator measurableSet_Icc)

theorem paperWeightSlope_measurable : Measurable paperWeightSlope := by
  unfold paperWeightSlope
  exact measurable_const.ite measurableSet_Ioo (measurable_const.ite measurableSet_Ioo measurable_const)

theorem paperMellinSlopeWeight_measurable : Measurable paperMellinSlopeWeight :=
  measurable_id.mul paperWeightSlope_measurable

theorem paperMellinPhaseWeight_measurable : Measurable paperMellinPhaseWeight :=
  measurable_id.mul paperWeight_continuous.measurable

theorem paperMellinPhysicalOfWeight_measurable {f : ℝ → ℝ} (hf : Measurable f)
    (sigma B : ℝ) : Measurable (paperMellinPhysicalOfWeight f sigma B) := by
  unfold paperMellinPhysicalOfWeight
  exact (by fun_prop : Measurable (fun v : ℝ => Real.exp (-sigma * v))).smul
    ((Complex.measurable_ofReal.comp (hf.comp (by fun_prop))).mul
      ((paperTwist_continuous B).measurable.comp (by fun_prop)))

theorem paperMellinPhysicalOfWeight_norm (f : ℝ → ℝ) (sigma B v : ℝ) :
    ‖paperMellinPhysicalOfWeight f sigma B v‖ =
      Real.exp (-sigma * v) * |f (Real.exp (-v))| := by
  rw [paperMellinPhysicalOfWeight, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_mul, norm_paperTwist, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

theorem paperMellinPhysicalOfWeight_norm_sq (f : ℝ → ℝ) (sigma B v : ℝ) :
    ‖paperMellinPhysicalOfWeight f sigma B v‖ ^ 2 =
      Real.exp (-2 * sigma * v) * f (Real.exp (-v)) ^ 2 := by
  rw [paperMellinPhysicalOfWeight_norm, mul_pow, sq_abs,
    ← Real.exp_nat_mul]
  congr 2
  ring

theorem paperWeight_le_four_mul {u : ℝ} (hu : 0 ≤ u) : paperWeight u ≤ 4 * u := by
  unfold paperWeight
  exact max_le (by positivity) (min_le_left _ _)

theorem paperMellinSlopeWeight_abs_le_three {u : ℝ} (hu : 0 < u) :
    |paperMellinSlopeWeight u| ≤ 3 := by
  unfold paperMellinSlopeWeight paperWeightSlope
  split_ifs with h h
  · rw [abs_of_nonneg (by positivity)]
    linarith [h.2]
  · simp only [mul_neg_one, abs_neg, abs_of_pos hu]
    exact h.2.le
  · norm_num

theorem paperMellinSlopeWeight_zero {u : ℝ} (hu : 3 ≤ u) :
    paperMellinSlopeWeight u = 0 := by
  unfold paperMellinSlopeWeight paperWeightSlope
  have h1 : u ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := by intro h; linarith [h.2]
  have h2 : u ∉ Ioo (2 : ℝ) 3 := by intro h; linarith [h.2]
  rw [ite_eq_right h1, ite_eq_right h2, mul_zero]

theorem paperMellinSlopeWeight_abs_le_four_mul {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    |paperMellinSlopeWeight u| ≤ 4 * u := by
  unfold paperMellinSlopeWeight paperWeightSlope
  have h2 : u ∉ Ioo (2 : ℝ) 3 := by intro h; linarith [h.1]
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    nlinarith
  · simp
    positivity

theorem paperMellinPhaseWeight_abs_le_three {u : ℝ} (hu : 0 < u) :
    |paperMellinPhaseWeight u| ≤ 3 := by
  by_cases h3 : 3 ≤ u
  · simp [paperMellinPhaseWeight, paperWeight_zero_right h3]
  · rw [paperMellinPhaseWeight, abs_mul, abs_of_pos hu,
      abs_of_nonneg (paperWeight_nonneg _)]
    exact (mul_le_of_le_one_right hu.le (paperWeight_le_one _)).trans (le_of_not_ge h3)

theorem paperMellinPhaseWeight_zero {u : ℝ} (hu : 3 ≤ u) :
    paperMellinPhaseWeight u = 0 := by
  simp [paperMellinPhaseWeight, paperWeight_zero_right hu]

theorem paperMellinPhaseWeight_abs_le_mul {u : ℝ} (hu : 0 < u) :
    |paperMellinPhaseWeight u| ≤ u := by
  rw [paperMellinPhaseWeight, abs_mul, abs_of_pos hu,
    abs_of_nonneg (paperWeight_nonneg _)]
  exact mul_le_of_le_one_right hu.le (paperWeight_le_one _)

theorem paperMellinPhysicalOfWeight_weighted_pow_bound
    {f : ℝ → ℝ} (hBound : ∀ u, 0 < u → |f u| ≤ 4)
    (hZero : ∀ u, 3 ≤ u → f u = 0)
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B v : ℝ) (m p : ℕ) (hp : 0 < p) :
    ‖(v ^ m) • paperMellinPhysicalOfWeight f sigma B v‖ ^ p ≤
      12 ^ p * paperPhysicalCompactMoment (m * p) v +
        4 ^ p * paperPositiveExpMoment (m * p) ((p : ℝ) / 4) v := by
  have hu : 0 < Real.exp (-v) := Real.exp_pos _
  have hf := hBound _ hu
  have hNorm : ‖(v ^ m) • paperMellinPhysicalOfWeight f sigma B v‖ =
      |v| ^ m * (Real.exp (-sigma * v) * |f (Real.exp (-v))|) := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, paperMellinPhysicalOfWeight_norm]
  rw [hNorm]
  by_cases hv : v ≤ 0
  · have hPos : v ∉ Ioi (0 : ℝ) := by simpa using not_lt.mpr hv
    simp only [paperPositiveExpMoment, indicator_of_notMem hPos, mul_zero, add_zero]
    by_cases hLow : -Real.log 3 ≤ v
    · have hExp : Real.exp (-sigma * v) ≤ 3 := by
        calc
          _ ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by nlinarith)
          _ ≤ Real.exp (Real.log 3) := Real.exp_le_exp.mpr (by linarith)
          _ = 3 := Real.exp_log (by norm_num)
      rw [paperPhysicalCompactMoment, indicator_of_mem (show v ∈ Icc (-Real.log 3) 0 from ⟨hLow, hv⟩)]
      have hA : |v| ^ m * (Real.exp (-sigma * v) * |f (Real.exp (-v))|) ≤
          12 * |v| ^ m := by
        have hMul := mul_le_mul hExp hf (abs_nonneg (f (Real.exp (-v)))) (by norm_num : (0 : ℝ) ≤ 3)
        nlinarith [mul_le_mul_of_nonneg_left hMul (pow_nonneg (abs_nonneg v) m)]
      calc
        _ ≤ (12 * |v| ^ m) ^ p := pow_le_pow_left₀ (by positivity) hA p
        _ = _ := by simp [mul_pow, ← pow_mul, mul_comm]
    · have hU : 3 ≤ Real.exp (-v) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        exact Real.exp_le_exp.mpr (by linarith)
      rw [hZero _ hU, abs_zero, mul_zero, mul_zero]
      have hOut : v ∉ Icc (-Real.log 3) 0 := fun h => hLow h.1
      simp only [paperPhysicalCompactMoment, indicator_of_notMem hOut, mul_zero]
      simp [ne_of_gt hp]
  · have hv0 : 0 ≤ v := (lt_of_not_ge hv).le
    have hExp : Real.exp (-sigma * v) ≤ Real.exp (-v / 4) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hA : |v| ^ m * (Real.exp (-sigma * v) * |f (Real.exp (-v))|) ≤
        4 * v ^ m * Real.exp (-v / 4) := by
      rw [abs_of_nonneg hv0]
      have hMul := mul_le_mul hExp hf (abs_nonneg (f (Real.exp (-v)))) (Real.exp_pos (-v / 4)).le
      nlinarith [mul_le_mul_of_nonneg_left hMul (pow_nonneg hv0 m)]
    have hOut : v ∉ Icc (-Real.log 3) 0 := fun h => hv h.2
    rw [paperPhysicalCompactMoment, indicator_of_notMem hOut,
      paperPositiveExpMoment, indicator_of_mem (show v ∈ Ioi (0 : ℝ) from lt_of_not_ge hv), mul_zero, zero_add]
    calc
      _ ≤ (4 * v ^ m * Real.exp (-v / 4)) ^ p := pow_le_pow_left₀ (by positivity) hA p
      _ = _ := by
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
        have he : Real.exp ((p : ℝ) * (-v / 4)) = Real.exp (-((p : ℝ) / 4) * v) := by
          congr 1
          ring
        rw [he]
        ring

theorem paperMellinPhysicalOfWeight_weighted_norm_pow_integrable
    {f : ℝ → ℝ} (hf : Measurable f)
    (hBound : ∀ u, 0 < u → |f u| ≤ 4) (hZero : ∀ u, 3 ≤ u → f u = 0)
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m p : ℕ) (hp : 0 < p) :
    Integrable (fun v : ℝ => ‖(v ^ m) • paperMellinPhysicalOfWeight f sigma B v‖ ^ p) := by
  have hMoment : 0 < (p : ℝ) / 4 := by positivity
  have hEnv := ((paperPhysicalCompactMoment_integrable (m * p)).const_mul ((12 : ℝ) ^ p)).add
    ((paperPositiveExpMoment_integrable (m * p) hMoment).const_mul ((4 : ℝ) ^ p))
  have hMeas : Measurable (fun v : ℝ => ‖(v ^ m) • paperMellinPhysicalOfWeight f sigma B v‖ ^ p) :=
    (measurable_id.pow_const m |>.smul (paperMellinPhysicalOfWeight_measurable hf sigma B)).norm.pow_const p
  apply hEnv.mono' hMeas.aestronglyMeasurable
  exact Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) p)]
    exact paperMellinPhysicalOfWeight_weighted_pow_bound hBound hZero hs0 hs1 B v m p hp

theorem paperMellinPhysicalOfWeight_weighted_integrable
    {f : ℝ → ℝ} (hf : Measurable f)
    (hBound : ∀ u, 0 < u → |f u| ≤ 4) (hZero : ∀ u, 3 ≤ u → f u = 0)
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m : ℕ) :
    Integrable (fun v : ℝ => (v ^ m) • paperMellinPhysicalOfWeight f sigma B v) := by
  have hMeas : AEStronglyMeasurable (fun v : ℝ => (v ^ m) • paperMellinPhysicalOfWeight f sigma B v) volume :=
    (measurable_id.pow_const m |>.smul (paperMellinPhysicalOfWeight_measurable hf sigma B)).aestronglyMeasurable
  apply (integrable_norm_iff hMeas).mp
  simpa only [pow_one] using paperMellinPhysicalOfWeight_weighted_norm_pow_integrable
    hf hBound hZero hs0 hs1 B m 1 (by norm_num)

theorem paperMellinPhysicalOfWeight_weighted_memLp_two
    {f : ℝ → ℝ} (hf : Measurable f)
    (hBound : ∀ u, 0 < u → |f u| ≤ 4) (hZero : ∀ u, 3 ≤ u → f u = 0)
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m : ℕ) :
    MemLp (fun v : ℝ => (v ^ m) • paperMellinPhysicalOfWeight f sigma B v) 2 := by
  have hMeas : AEStronglyMeasurable (fun v : ℝ => (v ^ m) • paperMellinPhysicalOfWeight f sigma B v) volume :=
    (measurable_id.pow_const m |>.smul (paperMellinPhysicalOfWeight_measurable hf sigma B)).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hMeas).mpr
    (paperMellinPhysicalOfWeight_weighted_norm_pow_integrable hf hBound hZero hs0 hs1 B m 2 (by norm_num))

theorem paperTwistedMellinPhysical_eq_ofWeight (sigma B : ℝ) :
    paperTwistedMellinPhysical sigma B = paperMellinPhysicalOfWeight paperWeight sigma B := rfl

theorem paperTwistedMellinPhysical_weighted_integrable
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m : ℕ) : Integrable (fun v : ℝ => (v ^ m) • paperTwistedMellinPhysical sigma B v) := by
  exact paperMellinPhysicalOfWeight_weighted_integrable paperWeight_continuous.measurable
    (fun u _ => by rw [abs_of_nonneg (paperWeight_nonneg _)]; linarith [paperWeight_le_one u])
    (fun _ hu => paperWeight_zero_right hu) hs0 hs1 B m

theorem paperTwistedMellinPhysical_integrable
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    Integrable (paperTwistedMellinPhysical sigma B) := by
  simpa only [pow_zero, one_smul] using paperTwistedMellinPhysical_weighted_integrable hs0 hs1 B 0

theorem paperTwistedMellinPhysical_moment_integrable
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    Integrable (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysical sigma B v) := by
  simpa only [pow_one, Complex.real_smul] using paperTwistedMellinPhysical_weighted_integrable hs0 hs1 B 1

theorem paperTwistedMellinPhysical_weighted_memLp_two
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m : ℕ) : MemLp (fun v : ℝ => (v ^ m) • paperTwistedMellinPhysical sigma B v) 2 := by
  exact paperMellinPhysicalOfWeight_weighted_memLp_two paperWeight_continuous.measurable
    (fun u _ => by rw [abs_of_nonneg (paperWeight_nonneg _)]; linarith [paperWeight_le_one u])
    (fun _ hu => paperWeight_zero_right hu) hs0 hs1 B m

theorem paperTwistedMellinPhysical_memLp_two
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    MemLp (paperTwistedMellinPhysical sigma B) 2 := by
  simpa only [pow_zero, one_smul] using paperTwistedMellinPhysical_weighted_memLp_two hs0 hs1 B 0

theorem paperTwistedMellinPhysical_moment_memLp_two
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    MemLp (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysical sigma B v) 2 := by
  simpa only [pow_one, Complex.real_smul] using paperTwistedMellinPhysical_weighted_memLp_two hs0 hs1 B 1

def paperTwistedMellinPhysicalSlope (sigma B : ℝ) : ℝ → ℂ :=
  paperMellinPhysicalOfWeight paperMellinSlopeWeight sigma B

def paperTwistedMellinPhysicalPhase (sigma B : ℝ) : ℝ → ℂ :=
  paperMellinPhysicalOfWeight paperMellinPhaseWeight sigma B

def paperTwistedMellinPhysicalMomentDerivative (sigma B v : ℝ) : ℂ :=
  paperTwistedMellinPhysical sigma B v + (v : ℂ) * paperTwistedMellinPhysicalDerivative sigma B v

theorem paperTwistedMellinPhysicalSlope_weighted_integrable
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m : ℕ) :
    Integrable (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalSlope sigma B v) := by
  exact paperMellinPhysicalOfWeight_weighted_integrable paperMellinSlopeWeight_measurable
    (fun u hu => (paperMellinSlopeWeight_abs_le_three hu).trans (by norm_num))
    (fun _ hu => paperMellinSlopeWeight_zero hu) hs0 hs1 B m

theorem paperTwistedMellinPhysicalPhase_weighted_integrable
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m : ℕ) :
    Integrable (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalPhase sigma B v) := by
  exact paperMellinPhysicalOfWeight_weighted_integrable paperMellinPhaseWeight_measurable
    (fun u hu => (paperMellinPhaseWeight_abs_le_three hu).trans (by norm_num))
    (fun _ hu => paperMellinPhaseWeight_zero hu) hs0 hs1 B m

theorem paperTwistedMellinPhysicalSlope_weighted_memLp_two
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m : ℕ) :
    MemLp (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalSlope sigma B v) 2 := by
  exact paperMellinPhysicalOfWeight_weighted_memLp_two paperMellinSlopeWeight_measurable
    (fun u hu => (paperMellinSlopeWeight_abs_le_three hu).trans (by norm_num))
    (fun _ hu => paperMellinSlopeWeight_zero hu) hs0 hs1 B m

theorem paperTwistedMellinPhysicalPhase_weighted_memLp_two
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m : ℕ) :
    MemLp (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalPhase sigma B v) 2 := by
  exact paperMellinPhysicalOfWeight_weighted_memLp_two paperMellinPhaseWeight_measurable
    (fun u hu => (paperMellinPhaseWeight_abs_le_three hu).trans (by norm_num))
    (fun _ hu => paperMellinPhaseWeight_zero hu) hs0 hs1 B m

theorem paperTwistedMellinPhysicalDerivative_weighted_eq
    (sigma B : ℝ) (m : ℕ) :
    (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalDerivative sigma B v) =
      (fun v : ℝ => -(sigma : ℂ) * (v ^ m • paperTwistedMellinPhysical sigma B v) -
        (v ^ m • paperTwistedMellinPhysicalSlope sigma B v) -
        paperTwistFrequency B * (v ^ m • paperTwistedMellinPhysicalPhase sigma B v)) := by
  funext v
  simp only [paperTwistedMellinPhysicalDerivative, paperTwistedDerivativeWeight,
    paperTwistedMellinPhysical, paperTwistedWeight, paperTwistedMellinPhysicalSlope,
    paperTwistedMellinPhysicalPhase, paperMellinPhysicalOfWeight,
    paperMellinSlopeWeight, paperMellinPhaseWeight, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem paperTwistedMellinPhysicalDerivative_weighted_integrable
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m : ℕ) :
    Integrable (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalDerivative sigma B v) := by
  rw [paperTwistedMellinPhysicalDerivative_weighted_eq]
  exact (((paperTwistedMellinPhysical_weighted_integrable hs0 hs1 B m).const_mul (-(sigma : ℂ))).sub
    (paperTwistedMellinPhysicalSlope_weighted_integrable hs0 hs1 B m)).sub
      ((paperTwistedMellinPhysicalPhase_weighted_integrable hs0 hs1 B m).const_mul (paperTwistFrequency B))

theorem paperTwistedMellinPhysicalDerivative_weighted_memLp_two
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2)
    (B : ℝ) (m : ℕ) :
    MemLp (fun v : ℝ => v ^ m • paperTwistedMellinPhysicalDerivative sigma B v) 2 := by
  rw [paperTwistedMellinPhysicalDerivative_weighted_eq]
  exact (((paperTwistedMellinPhysical_weighted_memLp_two hs0 hs1 B m).const_mul (-(sigma : ℂ))).sub
    (paperTwistedMellinPhysicalSlope_weighted_memLp_two hs0 hs1 B m)).sub
      ((paperTwistedMellinPhysicalPhase_weighted_memLp_two hs0 hs1 B m).const_mul (paperTwistFrequency B))

theorem paperTwistedMellinPhysicalDerivative_integrable
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    Integrable (paperTwistedMellinPhysicalDerivative sigma B) := by
  simpa only [pow_zero, one_smul] using paperTwistedMellinPhysicalDerivative_weighted_integrable hs0 hs1 B 0

theorem paperTwistedMellinPhysicalDerivative_moment_integrable
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    Integrable (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysicalDerivative sigma B v) := by
  simpa only [pow_one, Complex.real_smul] using paperTwistedMellinPhysicalDerivative_weighted_integrable hs0 hs1 B 1

theorem paperTwistedMellinPhysicalDerivative_memLp_two
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    MemLp (paperTwistedMellinPhysicalDerivative sigma B) 2 := by
  simpa only [pow_zero, one_smul] using paperTwistedMellinPhysicalDerivative_weighted_memLp_two hs0 hs1 B 0

theorem paperTwistedMellinPhysicalDerivative_moment_memLp_two
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    MemLp (fun v : ℝ => (v : ℂ) * paperTwistedMellinPhysicalDerivative sigma B v) 2 := by
  simpa only [pow_one, Complex.real_smul] using paperTwistedMellinPhysicalDerivative_weighted_memLp_two hs0 hs1 B 1

theorem paperTwistedMellinPhysicalMomentDerivative_integrable
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    Integrable (paperTwistedMellinPhysicalMomentDerivative sigma B) :=
  (paperTwistedMellinPhysical_integrable hs0 hs1 B).add
    (paperTwistedMellinPhysicalDerivative_moment_integrable hs0 hs1 B)

theorem paperTwistedMellinPhysicalMomentDerivative_memLp_two
    {sigma : ℝ} (hs0 : 1 / 4 ≤ sigma) (hs1 : sigma ≤ 1 / 2) (B : ℝ) :
    MemLp (paperTwistedMellinPhysicalMomentDerivative sigma B) 2 :=
  (paperTwistedMellinPhysical_memLp_two hs0 hs1 B).add
    (paperTwistedMellinPhysicalDerivative_moment_memLp_two hs0 hs1 B)

end GoldbachAudit.PaperA
