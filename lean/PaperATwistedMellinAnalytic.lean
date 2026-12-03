import PaperATwistedMellin
import PaperAMellinScalarIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Complex analyticity of the actual twisted Mellin transform by a proved exponential majorant. -/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology FourierTransform

namespace GoldbachAudit.PaperA

def paperTwistedMellinExpIntegrand (B : ℝ) (s : ℂ) (v : ℝ) : ℂ :=
  Complex.exp (-s * (v : ℂ)) * paperTwistedWeight B (Real.exp (-v))

def paperMellinComplexMajorant (m : ℕ) (lower upper v : ℝ) : ℝ :=
  (Icc (-Real.log 3) 0).indicator (fun v => |v| ^ m * Real.exp (-upper * v)) v +
    paperPositiveExpMoment m lower v

theorem paperMellinComplexMajorant_integrable (m : ℕ) {lower : ℝ}
    (hLower : 0 < lower) (upper : ℝ) : Integrable (paperMellinComplexMajorant m lower upper) := by
  have hCompact : IntegrableOn (fun v : ℝ => |v| ^ m * Real.exp (-upper * v))
      (Icc (-Real.log 3) 0) :=
    (by fun_prop : Continuous (fun v : ℝ => |v| ^ m * Real.exp (-upper * v))).integrableOn_Icc
  exact (hCompact.integrable_indicator measurableSet_Icc).add
    (paperPositiveExpMoment_integrable m hLower)

theorem paperTwistedMellinExpIntegrand_continuous (B : ℝ) (s : ℂ) :
    Continuous (paperTwistedMellinExpIntegrand B s) := by
  unfold paperTwistedMellinExpIntegrand
  exact (by fun_prop : Continuous (fun v : ℝ => Complex.exp (-s * (v : ℂ)))).mul
    ((paperTwistedWeight_continuous B).comp (by fun_prop))

theorem paperTwistedMellinExpIntegrand_norm (B : ℝ) (s : ℂ) (v : ℝ) (m : ℕ) :
    ‖(v : ℂ) ^ m * paperTwistedMellinExpIntegrand B s v‖ =
      |v| ^ m * (Real.exp (-s.re * v) * paperWeight (Real.exp (-v))) := by
  simp only [paperTwistedMellinExpIntegrand, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_exp, norm_paperTwistedWeight]
  congr 2
  simp

theorem paperTwistedMellinExpIntegrand_bound (B : ℝ) (s : ℂ) {lower upper : ℝ}
    (hLo : lower ≤ s.re) (hHi : s.re ≤ upper) (v : ℝ) (m : ℕ) :
    ‖(v : ℂ) ^ m * paperTwistedMellinExpIntegrand B s v‖ ≤
      paperMellinComplexMajorant m lower upper v := by
  rw [paperTwistedMellinExpIntegrand_norm]
  have hWeight : paperWeight (Real.exp (-v)) ≤ 1 := paperWeight_le_one _
  have hWeightPos : 0 ≤ paperWeight (Real.exp (-v)) := paperWeight_nonneg _
  by_cases hv : v ≤ 0
  · have hNotPos : v ∉ Ioi (0 : ℝ) := by exact not_lt.mpr hv
    simp only [paperMellinComplexMajorant, paperPositiveExpMoment,
      indicator_of_notMem hNotPos, add_zero]
    by_cases hLow : -Real.log 3 ≤ v
    · rw [indicator_of_mem (show v ∈ Icc (-Real.log 3) 0 from ⟨hLow, hv⟩)]
      have hExp : Real.exp (-s.re * v) ≤ Real.exp (-upper * v) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc
        _ ≤ |v| ^ m * Real.exp (-s.re * v) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_nonneg _) hWeight)
            (pow_nonneg (abs_nonneg v) m)
        _ ≤ _ := mul_le_mul_of_nonneg_left hExp (pow_nonneg (abs_nonneg v) m)
    · have hU : 3 ≤ Real.exp (-v) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        exact Real.exp_le_exp.mpr (by linarith)
      have hNot : v ∉ Icc (-Real.log 3) 0 := fun h => hLow h.1
      simp [indicator_of_notMem hNot, paperWeight_zero_right hU]
  · have hvPos : 0 < v := lt_of_not_ge hv
    have hNot : v ∉ Icc (-Real.log 3) 0 := fun h => hv h.2
    simp only [paperMellinComplexMajorant, indicator_of_notMem hNot, zero_add,
      paperPositiveExpMoment, indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hvPos),
      abs_of_pos hvPos]
    have hExp : Real.exp (-s.re * v) ≤ Real.exp (-lower * v) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      _ ≤ v ^ m * Real.exp (-s.re * v) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_nonneg _) hWeight)
          (pow_nonneg hvPos.le m)
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp (pow_nonneg hvPos.le m)

theorem paperTwistedMellinExpIntegrand_integrable (B : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (paperTwistedMellinExpIntegrand B s) := by
  have hMajor := paperMellinComplexMajorant_integrable 0 hs s.re
  apply hMajor.mono' (paperTwistedMellinExpIntegrand_continuous B s).aestronglyMeasurable
  filter_upwards with v
  simpa only [pow_zero, one_mul] using
    paperTwistedMellinExpIntegrand_bound B s le_rfl le_rfl v 0

theorem paperTwistedMellin_eq_expIntegral (B : ℝ) (s : ℂ) :
    paperTwistedMellin B s = ∫ v : ℝ, paperTwistedMellinExpIntegrand B s v := by
  rw [paperTwistedMellin_eq_mellin, mellin_eq_fourier, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with v
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_exp,
    RCLike.inner_apply, conj_trivial]
  unfold paperTwistedMellinExpIntegrand
  have hPi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by positivity : 0 < 2 * Real.pi))
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  have hS := Complex.re_add_im s
  field_simp
  linear_combination congrArg (fun z : ℂ => -z * (v : ℂ)) hS

theorem paperTwistedMellinExpIntegral_hasDerivAt (B : ℝ) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ => ∫ v : ℝ, paperTwistedMellinExpIntegrand B z v)
      (∫ v : ℝ, -(v : ℂ) * paperTwistedMellinExpIntegrand B s v) s := by
  let S : Set ℂ := {z | s.re / 2 < z.re ∧ z.re < s.re + 1}
  have hOpen : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have hS : S ∈ 𝓝 s := by
    apply hOpen.mem_nhds
    change s.re / 2 < s.re ∧ s.re < s.re + 1
    constructor <;> linarith
  have hMeas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (paperTwistedMellinExpIntegrand B z) :=
    .of_forall (fun z => (paperTwistedMellinExpIntegrand_continuous B z).aestronglyMeasurable)
  have hDerivMeas : AEStronglyMeasurable
      (fun v : ℝ => -(v : ℂ) * paperTwistedMellinExpIntegrand B s v) :=
    ((Complex.continuous_ofReal.neg).mul (paperTwistedMellinExpIntegrand_continuous B s)).aestronglyMeasurable
  have hBound : ∀ᵐ v : ℝ, ∀ z ∈ S,
      ‖-(v : ℂ) * paperTwistedMellinExpIntegrand B z v‖ ≤
        paperMellinComplexMajorant 1 (s.re / 2) (s.re + 1) v := by
    filter_upwards with v z hz
    simpa only [norm_mul, norm_neg, pow_one] using
      paperTwistedMellinExpIntegrand_bound B z hz.1.le hz.2.le v 1
  have hDiff : ∀ᵐ v : ℝ, ∀ z ∈ S,
      HasDerivAt (fun z : ℂ => paperTwistedMellinExpIntegrand B z v)
        (-(v : ℂ) * paperTwistedMellinExpIntegrand B z v) z := by
    filter_upwards with v z _
    have h := (((hasDerivAt_id z).neg.mul_const (v : ℂ)).cexp).mul_const
      (paperTwistedWeight B (Real.exp (-v)))
    convert! h using 1
    simp only [paperTwistedMellinExpIntegrand, neg_mul, one_mul, Pi.neg_apply, id_eq]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hMeas
    (paperTwistedMellinExpIntegrand_integrable B hs) hDerivMeas hBound
    (paperMellinComplexMajorant_integrable 1 (by linarith : 0 < s.re / 2) (s.re + 1)) hDiff).2

theorem paperTwistedMellin_differentiableAt (B : ℝ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (paperTwistedMellin B) s := by
  have hFunction : paperTwistedMellin B = fun z : ℂ =>
      ∫ v : ℝ, paperTwistedMellinExpIntegrand B z v := funext (paperTwistedMellin_eq_expIntegral B)
  rw [hFunction]
  exact (paperTwistedMellinExpIntegral_hasDerivAt B hs).differentiableAt

theorem paperTwistedMellin_analyticAt (B : ℝ) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (paperTwistedMellin B) s := by
  have hDiff : DifferentiableOn ℂ (paperTwistedMellin B) {z : ℂ | 0 < z.re} :=
    fun z hz => (paperTwistedMellin_differentiableAt B hz).differentiableWithinAt
  exact hDiff.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hs)

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperTwistedMellin_eq_expIntegral
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_eq_expIntegral
#check GoldbachAudit.PaperA.paperTwistedMellin_analyticAt
#print axioms GoldbachAudit.PaperA.paperTwistedMellin_analyticAt
