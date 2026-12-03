import GoldbachAudit.PaperAMajorModel
import GoldbachAudit.PaperAAssembly
import Mathlib.Algebra.Ring.Int.Parity

/-! The even-frequency Parseval identity and the half-period energy remark. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Complex
open scoped BigOperators ComplexConjugate

namespace GoldbachAudit.PaperA

def paperHalfTurn : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

def paperHalfTranslate (f : AddCircle (1 : ℝ) → ℂ) (x : AddCircle (1 : ℝ)) : ℂ :=
  f (x + paperHalfTurn)

def paperEvenProjection (f : AddCircle (1 : ℝ) → ℂ) (x : AddCircle (1 : ℝ)) : ℂ :=
  (1 / 2 : ℂ) * (f x + paperHalfTranslate f x)

def paperEvenFourierEnergy (f : AddCircle (1 : ℝ) → ℂ) : ℝ :=
  ∑' n : ℤ, if Even n then ‖fourierCoeff f n‖ ^ 2 else 0

theorem paperHalfTranslate_memLp_two {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    MemLp (paperHalfTranslate f) 2 AddCircle.haarAddCircle := by
  exact hf.comp_measurePreserving (measurePreserving_add_right AddCircle.haarAddCircle paperHalfTurn)

theorem paperEvenProjection_memLp_two {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    MemLp (paperEvenProjection f) 2 AddCircle.haarAddCircle :=
  (hf.add (paperHalfTranslate_memLp_two hf)).const_mul (1 / 2 : ℂ)

theorem paper_fourier_add_argument (n : ℤ) (x a : AddCircle (1 : ℝ)) :
    fourier n (x + a) = fourier n x * fourier n a := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem paper_fourier_half_turn (n : ℤ) :
    fourier n paperHalfTurn = if Even n then (1 : ℂ) else -1 := by
  calc
    _ = Complex.exp ((n : ℂ) * ((Real.pi : ℂ) * Complex.I)) := by
      rw [paperHalfTurn, fourier_coe_apply]
      congr 1
      push_cast
      ring
    _ = (-1 : ℂ) ^ n := by rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    _ = _ := neg_one_zpow_eq_ite

theorem paper_fourierCoeff_translate (f : AddCircle (1 : ℝ) → ℂ)
    (a : AddCircle (1 : ℝ)) (n : ℤ) :
    fourierCoeff (fun x => f (x + a)) n = fourier n a * fourierCoeff f n := by
  have hCancel : fourier n a * fourier (-n) a = 1 := by
    rw [← fourier_add]
    simp
  unfold fourierCoeff
  simp only [smul_eq_mul]
  calc
    _ = ∫ x : AddCircle (1 : ℝ),
        fourier n a * (fourier (-n) (x + a) * f (x + a)) ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards with x
      rw [paper_fourier_add_argument]
      symm
      calc
        _ = (fourier n a * fourier (-n) a) * (fourier (-n) x * f (x + a)) := by ring
        _ = _ := by rw [hCancel, one_mul]
    _ = fourier n a * (∫ x : AddCircle (1 : ℝ),
        fourier (-n) (x + a) * f (x + a) ∂AddCircle.haarAddCircle) := integral_const_mul _ _
    _ = _ := by rw [integral_add_right_eq_self (fun x => fourier (-n) x * f x) a]

theorem paperEvenProjection_fourierCoeff {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) (n : ℤ) :
    fourierCoeff (paperEvenProjection f) n = if Even n then fourierCoeff f n else 0 := by
  have hi := hf.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hs := (paperHalfTranslate_memLp_two hf).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hAdd := congrArg (fun F : ℤ → ℂ => F n) (fourierCoeff.add hi hs)
  simp only [Pi.add_apply] at hAdd
  have hProjection : fourierCoeff (paperEvenProjection f) n =
      (1 / 2 : ℂ) * (fourierCoeff f n + fourierCoeff (paperHalfTranslate f) n) := by
    change fourierCoeff (fun x => (1 / 2 : ℂ) * (f x + paperHalfTranslate f x)) n = _
    rw [fourierCoeff.const_mul]
    exact congrArg (fun z : ℂ => (1 / 2 : ℂ) * z) hAdd
  rw [hProjection, show paperHalfTranslate f = (fun x => f (x + paperHalfTurn)) from rfl,
    paper_fourierCoeff_translate, paper_fourier_half_turn]
  by_cases hEven : Even n
  · simp only [ite_eq_left hEven, one_mul]
    ring
  · simp [hEven]

theorem paper_actual_parseval {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    (∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2) =
      ∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  have h := tsum_sq_fourierCoeff (hf.toLp f)
  simp only [fourierCoeff_memLp_toLp] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem paperEvenFourierEnergy_eq_projection_integral {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    paperEvenFourierEnergy f =
      ∫ x : AddCircle (1 : ℝ), ‖paperEvenProjection f x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  calc
    _ = ∑' n : ℤ, ‖fourierCoeff (paperEvenProjection f) n‖ ^ 2 := by
      apply tsum_congr
      intro n
      rw [paperEvenProjection_fourierCoeff hf]
      by_cases hEven : Even n <;> simp [hEven]
    _ = _ := paper_actual_parseval (paperEvenProjection_memLp_two hf)

theorem paper_complex_even_projection_norm_identity (z w : ℂ) :
    4 * ‖(1 / 2 : ℂ) * (z + w)‖ ^ 2 =
      ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * conj w).re := by
  rw [norm_mul, mul_pow]
  norm_num only [norm_div, norm_one, norm_ofNat, one_div, inv_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem paperEvenProjection_cross_integrable {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    Integrable (fun x => (f x * conj (paperHalfTranslate f x)).re) AddCircle.haarAddCircle := by
  have hiF := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hs := paperHalfTranslate_memLp_two hf
  have hiS := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs
  have hp := paperEvenProjection_memLp_two hf
  have hiP := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have hInt := (hiP.const_mul 2).sub ((hiF.add hiS).const_mul (1 / 2 : ℝ))
  apply hInt.congr
  filter_upwards with x
  have h := paper_complex_even_projection_norm_identity (f x) (paperHalfTranslate f x)
  change 2 * ‖paperEvenProjection f x‖ ^ 2 - (1 / 2 : ℝ) * (‖f x‖ ^ 2 + ‖paperHalfTranslate f x‖ ^ 2) = _
  change 4 * ‖paperEvenProjection f x‖ ^ 2 = _ at h
  linarith

theorem paperEvenFourierEnergy_eq_integral {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    paperEvenFourierEnergy f = (1 / 2 : ℝ) *
      ∫ x : AddCircle (1 : ℝ),
        (‖f x‖ ^ 2 + (f x * conj (f (x + paperHalfTurn))).re) ∂AddCircle.haarAddCircle := by
  have hiF := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hs := paperHalfTranslate_memLp_two hf
  have hiS := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs
  have hp := paperEvenProjection_memLp_two hf
  have hiP := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have hiCross := paperEvenProjection_cross_integrable hf
  have hPointwise : (fun x : AddCircle (1 : ℝ) => 4 * ‖paperEvenProjection f x‖ ^ 2) =
      (fun x : AddCircle (1 : ℝ) => (‖f x‖ ^ 2 + ‖paperHalfTranslate f x‖ ^ 2) +
        2 * (f x * conj (paperHalfTranslate f x)).re) := by
    funext x
    exact paper_complex_even_projection_norm_identity _ _
  have hIntegral := congrArg (fun F : AddCircle (1 : ℝ) → ℝ => ∫ x, F x ∂AddCircle.haarAddCircle) hPointwise
  have hiFS : Integrable (fun x => ‖f x‖ ^ 2 + ‖paperHalfTranslate f x‖ ^ 2) AddCircle.haarAddCircle := hiF.add hiS
  have hSplitFirst := integral_add hiFS (hiCross.const_mul 2)
  have hSplitSecond := integral_add hiF hiS
  have hSplitFinal := integral_add hiF hiCross
  rw [integral_const_mul, hSplitFirst, hSplitSecond, integral_const_mul] at hIntegral
  have hShiftIntegral : (∫ x : AddCircle (1 : ℝ), ‖paperHalfTranslate f x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_add_right_eq_self (fun x => ‖f x‖ ^ 2) paperHalfTurn
  rw [hShiftIntegral] at hIntegral
  rw [paperEvenFourierEnergy_eq_projection_integral hf]
  change (∫ x : AddCircle (1 : ℝ), ‖paperEvenProjection f x‖ ^ 2 ∂AddCircle.haarAddCircle) =
    (1 / 2 : ℝ) * (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ 2 +
      (f x * conj (paperHalfTranslate f x)).re ∂AddCircle.haarAddCircle)
  rw [hSplitFinal]
  linarith

theorem paperHalfPeriod_even_energy_eq_full {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle)
    (hHalf : ∀ x, f (x + paperHalfTurn) = f x) :
    paperEvenFourierEnergy f =
      ∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  have hProjection : paperEvenProjection f = f := by
    funext x
    rw [paperEvenProjection, paperHalfTranslate, hHalf]
    ring
  rw [paperEvenFourierEnergy_eq_projection_integral hf, hProjection]

theorem paperHalfPeriod_odd_fourierCoeff_eq_zero {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle)
    (hHalf : ∀ x, f (x + paperHalfTurn) = f x) {n : ℤ} (hn : Odd n) :
    fourierCoeff f n = 0 := by
  have hProjection : paperEvenProjection f = f := by
    funext x
    rw [paperEvenProjection, paperHalfTranslate, hHalf]
    ring
  have h := paperEvenProjection_fourierCoeff hf n
  rw [hProjection] at h
  simpa only [ite_eq_right (Int.not_even_iff_odd.mpr hn)] using h

theorem paper_unitCircle_integral_eq_interval (F : AddCircle (1 : ℝ) → ℝ) :
    (∫ x : AddCircle (1 : ℝ), F x ∂AddCircle.haarAddCircle) =
      ∫ x in (0 : ℝ)..1, F (x : AddCircle (1 : ℝ)) := by
  have h := AddCircle.intervalIntegral_preimage (1 : ℝ) (0 : ℝ) F
  rw [AddCircle.volume_eq_smul_haarAddCircle] at h
  simpa only [zero_add, ENNReal.ofReal_one, one_smul] using h.symm

theorem paper_fourierCoeff_zero_one (f : AddCircle (1 : ℝ) → ℂ) (n : ℤ) :
    fourierCoeff f n = ∫ x in (0 : ℝ)..1,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)) *
        f (x : AddCircle (1 : ℝ)) := by
  rw [fourierCoeff_eq_intervalIntegral f n 0]
  simp only [one_div_one, one_smul, zero_add]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [fourier_coe_apply, smul_eq_mul]
  apply congrArg (fun z : ℂ => z * f (x : AddCircle (1 : ℝ)))
  apply congrArg Complex.exp
  push_cast
  ring

theorem paperEvenFourierEnergy_eq_zero_one_integral {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    paperEvenFourierEnergy f = (1 / 2 : ℝ) *
      ∫ x in (0 : ℝ)..1,
        (‖f (x : AddCircle (1 : ℝ))‖ ^ 2 +
          (f (x : AddCircle (1 : ℝ)) * conj (f ((x + 1 / 2 : ℝ) : AddCircle (1 : ℝ)))).re) := by
  rw [paperEvenFourierEnergy_eq_integral hf, paper_unitCircle_integral_eq_interval]
  simp only [paperHalfTurn, AddCircle.coe_add]

theorem paperEvenFourierEnergy_constant_one :
    paperEvenFourierEnergy (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) = 1 := by
  rw [paperHalfPeriod_even_energy_eq_full (memLp_const (1 : ℂ)) (fun _ => rfl)]
  simp

theorem paperActualResidual_even_fourier_energy (X : ℝ) :
    let T : AddCircle (1 : ℝ) → ℂ := fun x => mangoldtSum X x ^ 2 - paperMajorModel X x ^ 2
    paperEvenFourierEnergy T = (1 / 2 : ℝ) *
      ∫ x : AddCircle (1 : ℝ),
        (‖T x‖ ^ 2 + (T x * conj (T (x + paperHalfTurn))).re) ∂AddCircle.haarAddCircle := by
  apply paperEvenFourierEnergy_eq_integral
  exact square_sub_square_memLp_two _ _ (mangoldtSum_memLp X 4) (paperMajorModel_memLp X 4)

end GoldbachAudit.PaperA
