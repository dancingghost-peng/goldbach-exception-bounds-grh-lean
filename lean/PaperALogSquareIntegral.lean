import PaperALogIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-!
The logarithmic square integral used in the uniform twisted Mellin bound.
Its tail is integrated by an explicit primitive, including convergence
and integrability, rather than being assumed as a numerical certificate.
-/

noncomputable section

open Real MeasureTheory Set Filter
open scoped Topology

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def logTailPrimitive (c x : ℝ) : ℝ := -((c + Real.log x) ^ 2 + 2 * (c + Real.log x) + 2) / x

theorem logTailPrimitive_hasDerivAt (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logTailPrimitive c) ((c + Real.log x) ^ 2 / x ^ 2) x := by
  have hA := (Real.hasDerivAt_log hx.ne').const_add c
  have h := ((((hA.pow 2).add (hA.const_mul 2)).add_const 2).neg).div (hasDerivAt_id x) hx.ne'
  convert h using 1
  · funext y
    dsimp [logTailPrimitive]
  · dsimp
    norm_num
    field_simp
    <;> ring

theorem logTailPrimitive_tendsto (c : ℝ) :
    Tendsto (logTailPrimitive c) atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, pow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h0 : Tendsto (fun x : ℝ => (c ^ 2 + 2 * c + 2) / x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
        Tendsto (fun x : ℝ => (c ^ 2 + 2 * c + 2) * x⁻¹) atTop (𝓝 ((c ^ 2 + 2 * c + 2) * 0)))
  have h := ((h2.add (h1.const_mul (2 * c + 2))).add h0).neg
  convert h using 1
  · funext x
    unfold logTailPrimitive
    ring
  · norm_num

theorem logSquareTail_integrable (c : ℝ) :
    IntegrableOn (fun x : ℝ => (c + Real.log x) ^ 2 / x ^ 2) (Ioi 1) := by
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx => logTailPrimitive_hasDerivAt c (by have hxx : (1 : ℝ) ≤ x := hx; linarith))
    (fun x _ => by positivity) (logTailPrimitive_tendsto c)

theorem logSquareTail_integral (c : ℝ) :
    (∫ x : ℝ in Ioi 1, (c + Real.log x) ^ 2 / x ^ 2) = c ^ 2 + 2 * c + 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := (1 : ℝ)) (fun x hx => logTailPrimitive_hasDerivAt c (by have hxx : (1 : ℝ) ≤ x := hx; linarith))
    (fun x _ => by positivity) (logTailPrimitive_tendsto c)
  simpa only [logTailPrimitive, Real.log_one, add_zero, one_pow, div_one, zero_sub, neg_neg] using h

def positiveLogSquareTail (c t : ℝ) : ℝ :=
  (Ioi 1).indicator (fun x : ℝ => (c + Real.log x) ^ 2 / x ^ 2) t

def doubleLogSquareTail (c t : ℝ) : ℝ := positiveLogSquareTail c t + positiveLogSquareTail c (-t)

theorem positiveLogSquareTail_integrable (c : ℝ) : Integrable (positiveLogSquareTail c) :=
  (logSquareTail_integrable c).integrable_indicator measurableSet_Ioi

theorem positiveLogSquareTail_integral (c : ℝ) :
    (∫ t : ℝ, positiveLogSquareTail c t) = c ^ 2 + 2 * c + 2 := by
  unfold positiveLogSquareTail
  rw [integral_indicator measurableSet_Ioi, logSquareTail_integral]

theorem doubleLogSquareTail_integrable (c : ℝ) : Integrable (doubleLogSquareTail c) :=
  (positiveLogSquareTail_integrable c).add (positiveLogSquareTail_integrable c).comp_neg

theorem doubleLogSquareTail_integral (c : ℝ) :
    (∫ t : ℝ, doubleLogSquareTail c t) = 2 * (c ^ 2 + 2 * c + 2) := by
  unfold doubleLogSquareTail
  rw [integral_add (positiveLogSquareTail_integrable c)
    (positiveLogSquareTail_integrable c).comp_neg,
    integral_neg_eq_self (positiveLogSquareTail c) volume, positiveLogSquareTail_integral]
  ring

theorem doubleLogSquareTail_eq (c t : ℝ) :
    doubleLogSquareTail c t = if 1 < |t| then (c + Real.log |t|) ^ 2 / t ^ 2 else 0 := by
  by_cases ht : 0 ≤ t
  · have hNeg : ¬1 < -t := by linarith
    simp [doubleLogSquareTail, positiveLogSquareTail, Set.indicator, abs_of_nonneg ht, hNeg]
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have hPos : ¬1 < t := by linarith
    simp [doubleLogSquareTail, positiveLogSquareTail, Set.indicator, abs_of_nonpos ht', hPos]

def logSquareMajorant (t : ℝ) : ℝ :=
  (Icc (-1) 1).indicator (fun _ : ℝ => Real.log 2 ^ 2) t + doubleLogSquareTail (Real.log 2) t

theorem logSquareMajorant_integrable : Integrable logSquareMajorant := by
  have hCore : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => Real.log 2 ^ 2)) :=
    (integrableOn_const (by simp : volume (Icc (-1 : ℝ) 1) ≠ ⊤)).integrable_indicator measurableSet_Icc
  exact hCore.add (doubleLogSquareTail_integrable _)

theorem logSquareMajorant_integral :
    (∫ t : ℝ, logSquareMajorant t) = 4 * Real.log 2 ^ 2 + 4 * Real.log 2 + 4 := by
  have hCore : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => Real.log 2 ^ 2)) :=
    (integrableOn_const (by simp : volume (Icc (-1 : ℝ) 1) ≠ ⊤)).integrable_indicator measurableSet_Icc
  unfold logSquareMajorant
  rw [integral_add hCore (doubleLogSquareTail_integrable _),
    integral_indicator measurableSet_Icc, doubleLogSquareTail_integral, integral_const]
  norm_num
  ring

theorem logSquare_pointwise_bound (t : ℝ) :
    Real.log (1 + |t|) ^ 2 / (1 + t ^ 2) ≤ logSquareMajorant t := by
  have hDen : 0 < 1 + t ^ 2 := by positivity
  have hLogNonneg : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hLogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold logSquareMajorant
  rw [doubleLogSquareTail_eq]
  by_cases ht : 1 < |t|
  · rw [ite_eq_left ht]
    have hNotCore : t ∉ Icc (-1 : ℝ) 1 := by
      intro h
      exact not_le_of_gt ht (abs_le.mpr h)
    rw [indicator_of_notMem hNotCore, zero_add]
    have htPos : 0 < |t| := by linarith
    have hUpper : Real.log (1 + |t|) ≤ Real.log 2 + Real.log |t| := by
      calc
        _ ≤ Real.log (2 * |t|) := Real.log_le_log (by positivity) (by linarith)
        _ = _ := Real.log_mul (by norm_num) htPos.ne'
    have hUpperNonneg : 0 ≤ Real.log 2 + Real.log |t| :=
      add_nonneg hLogTwo (Real.log_nonneg ht.le)
    have hSq := (sq_le_sq₀ hLogNonneg hUpperNonneg).2 hUpper
    calc
      _ ≤ (Real.log 2 + Real.log |t|) ^ 2 / (1 + t ^ 2) :=
        div_le_div_of_nonneg_right hSq hDen.le
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by nlinarith [sq_abs t]) (by linarith)
  · rw [ite_eq_right ht, add_zero]
    have hCore : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp (le_of_not_gt ht)
    rw [indicator_of_mem hCore]
    have hUpper := Real.log_le_log (by positivity : 0 < 1 + |t|) (show 1 + |t| ≤ 2 by linarith)
    have hSq := (sq_le_sq₀ hLogNonneg hLogTwo).2 hUpper
    apply (div_le_iff₀ hDen).2
    nlinarith [sq_nonneg t, sq_nonneg (Real.log 2)]

theorem logSquare_integrable : Integrable (fun t : ℝ => Real.log (1 + |t|) ^ 2 / (1 + t ^ 2)) := by
  have hCont : Continuous (fun t : ℝ => Real.log (1 + |t|) ^ 2 / (1 + t ^ 2)) := by
    apply Continuous.div
    · apply Continuous.pow
      exact (continuous_const.add continuous_abs).log (fun t =>
        ne_of_gt (by linarith [abs_nonneg t] : 0 < 1 + |t|))
    · fun_prop
    · intro t
      positivity
  apply logSquareMajorant_integrable.mono' hCont.aestronglyMeasurable
  filter_upwards with t
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.log (1 + |t|) ^ 2 / (1 + t ^ 2))] using
    logSquare_pointwise_bound t

theorem logSquare_integral_lt_nine :
    (∫ t : ℝ, Real.log (1 + |t|) ^ 2 / (1 + t ^ 2)) < 9 := by
  have h := integral_mono logSquare_integrable logSquareMajorant_integrable logSquare_pointwise_bound
  rw [logSquareMajorant_integral] at h
  have hNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hUpper : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  nlinarith

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.logSquare_integral_lt_nine
#print axioms GoldbachAudit.PaperA.logSquare_integral_lt_nine
