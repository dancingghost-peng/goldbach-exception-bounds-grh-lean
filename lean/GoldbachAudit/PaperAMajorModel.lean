import GoldbachAudit.PaperAWeight
import GoldbachAudit.PaperAContinuousFourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
The actual major-arc model of Paper A.  The continuous integral is written
in the paper's normalized variable u=v/X.  The local coordinate takes values
in (-1/2,1/2], so each summand is supported on its circular rational arc.
The construction and Lp membership use no GRH input.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperPhase (beta v : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * beta * v : ℝ) : ℂ) * Complex.I)

theorem paperPhase_norm (beta v : ℝ) : ‖paperPhase beta v‖ = 1 := by
  simp [paperPhase, Complex.norm_exp]

theorem paperPhase_continuous : Continuous (fun p : ℝ × ℝ => paperPhase p.1 p.2) := by
  unfold paperPhase
  fun_prop

/-- The paper's continuous exponential integral after the substitution v=Xu. -/
def paperContinuousTerm (X beta : ℝ) : ℂ :=
  (X : ℂ) * ∫ u in (0 : ℝ)..3, (paperWeight u : ℂ) * paperPhase beta (X * u)

theorem paperContinuousTerm_norm (X beta : ℝ) :
    ‖paperContinuousTerm X beta‖ ≤ 3 * |X| := by
  have hBound : ‖∫ u in (0 : ℝ)..3,
      (paperWeight u : ℂ) * paperPhase beta (X * u)‖ ≤ 3 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (3 : ℝ)) (C := (1 : ℝ))
      (f := fun u => (paperWeight u : ℂ) * paperPhase beta (X * u)) (fun u _ => by
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          paperPhase_norm, mul_one, abs_of_nonneg (paperWeight_nonneg u)] using
          paperWeight_le_one u)
    norm_num at h
    exact h
  unfold paperContinuousTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith only [mul_le_mul_of_nonneg_left hBound (abs_nonneg X)]

theorem paperContinuousTerm_continuous (X : ℝ) : Continuous (paperContinuousTerm X) := by
  have hJoint : Continuous (fun p : ℝ × ℝ =>
      (paperWeight p.2 : ℂ) * paperPhase p.1 (X * p.2)) := by
    apply (Complex.continuous_ofReal.comp
      (paperWeight_continuous.comp continuous_snd)).mul
    unfold paperPhase
    fun_prop
  have hCompactIntegral : Continuous (fun beta : ℝ =>
      ∫ u in Icc (0 : ℝ) 3, (paperWeight u : ℂ) * paperPhase beta (X * u)) :=
    continuous_parametric_integral_of_continuous
      (f := fun beta u : ℝ => (paperWeight u : ℂ) * paperPhase beta (X * u))
      hJoint isCompact_Icc
  have hIntegral : Continuous (fun beta : ℝ => ∫ u in (0 : ℝ)..3,
      (paperWeight u : ℂ) * paperPhase beta (X * u)) := by
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
      integral_Icc_eq_integral_Ioc] using hCompactIntegral
  change Continuous (fun beta : ℝ => (X : ℂ) *
    ∫ u in (0 : ℝ)..3, (paperWeight u : ℂ) * paperPhase beta (X * u))
  exact continuous_const.mul hIntegral

/-- The constructed continuous term is the actual inverse Fourier transform. -/
theorem paperContinuousTerm_eq_kernel {X : ℝ} (hX : 0 < X) (beta : ℝ) :
    paperContinuousTerm X beta = continuousPaperKernel X beta := by
  rw [continuousPaperKernel_eq_scaled_interval hX beta]
  rfl

/-- Identify the normalized construction with the full real-axis integral in the paper. -/
theorem paperContinuousTerm_eq_integral {X : ℝ} (hX : 0 < X) (beta : ℝ) :
    paperContinuousTerm X beta =
      ∫ v : ℝ, (paperWeight (v / X) : ℂ) * paperPhase beta v := by
  rw [paperContinuousTerm_eq_kernel hX beta, continuousPaperKernel_eq_integral]
  rfl

/-- The signed representative of a point of the unit circle. -/
def paperArcCoordinate (x : AddCircle (1 : ℝ)) : ℝ :=
  ((AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2 : ℝ))) x : ℝ)

theorem paperArcCoordinate_measurable : Measurable paperArcCoordinate :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2 : ℝ))).measurable

def paperArcRadius (X : ℝ) (h : ℕ) : ℝ :=
  1 / (100 * (h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))

def paperArcCoefficient (h : ℕ) : ℂ :=
  (((ArithmeticFunction.moebius h : ℤ) : ℝ) / (Nat.totient h : ℝ) : ℝ)

def paperArcTerm (X : ℝ) (h a : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  let beta := paperArcCoordinate (x - (((a : ℝ) / (h : ℝ) : ℝ) : AddCircle (1 : ℝ)))
  if |beta| ≤ paperArcRadius X h then
    paperArcCoefficient h * paperContinuousTerm X beta else 0

theorem paperArcTerm_measurable (X : ℝ) (h a : ℕ) : Measurable (paperArcTerm X h a) := by
  have hb : Measurable (fun x : AddCircle (1 : ℝ) =>
      paperArcCoordinate (x - (((a : ℝ) / (h : ℝ) : ℝ) : AddCircle (1 : ℝ)))) :=
    paperArcCoordinate_measurable.comp (measurable_id.sub_const _)
  unfold paperArcTerm
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hb) measurable_const)
    (measurable_const.mul ((paperContinuousTerm_continuous X).measurable.comp hb))
    measurable_const

theorem paperArcTerm_norm (X : ℝ) (h a : ℕ) (x : AddCircle (1 : ℝ)) :
    ‖paperArcTerm X h a x‖ ≤ ‖paperArcCoefficient h‖ * (3 * |X|) := by
  unfold paperArcTerm
  dsimp only
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (paperContinuousTerm_norm X _) (norm_nonneg _)
  · simp only [norm_zero]
    positivity

def paperMajorDenominators (X : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊

def paperMajorNumerators (h : ℕ) : Finset ℕ :=
  (Finset.range h).filter (fun a => a.Coprime h)

/-- Sum the original mu(h)/phi(h) model over all reduced rational centers. -/
def paperMajorModel (X : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ h ∈ paperMajorDenominators X, ∑ a ∈ paperMajorNumerators h, paperArcTerm X h a x

theorem paperMajorModel_measurable (X : ℝ) : Measurable (paperMajorModel X) := by
  unfold paperMajorModel
  apply Finset.measurable_sum
  intro h _
  apply Finset.measurable_sum
  intro a _
  exact paperArcTerm_measurable X h a

theorem paperMajorModel_norm (X : ℝ) (x : AddCircle (1 : ℝ)) :
    ‖paperMajorModel X x‖ ≤
      ∑ h ∈ paperMajorDenominators X, ∑ _a ∈ paperMajorNumerators h,
        ‖paperArcCoefficient h‖ * (3 * |X|) := by
  unfold paperMajorModel
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h _
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun a _ => paperArcTerm_norm X h a x)

/-- In particular, the specific major-arc model belongs to L4 without an analytic input. -/
theorem paperMajorModel_memLp (X : ℝ) (p : ENNReal) :
    MemLp (paperMajorModel X) p AddCircle.haarAddCircle :=
  MemLp.of_bound (paperMajorModel_measurable X).aestronglyMeasurable _
    (Filter.Eventually.of_forall (paperMajorModel_norm X))

def paperMajorArcs (X : ℝ) : Set (AddCircle (1 : ℝ)) :=
  {x | ∃ h ∈ paperMajorDenominators X, ∃ a ∈ paperMajorNumerators h,
    |paperArcCoordinate (x - (((a : ℝ) / (h : ℝ) : ℝ) : AddCircle (1 : ℝ)))| ≤
      paperArcRadius X h}

/-- The explicit model vanishes on the minor arcs by construction. -/
theorem paperMajorModel_eq_zero_of_not_mem {X : ℝ} {x : AddCircle (1 : ℝ)}
    (hx : x ∉ paperMajorArcs X) : paperMajorModel X x = 0 := by
  unfold paperMajorModel
  apply Finset.sum_eq_zero
  intro h hh
  apply Finset.sum_eq_zero
  intro a ha
  unfold paperArcTerm
  dsimp only
  apply ite_eq_right
  intro hArc
  exact hx ⟨h, hh, a, ha, hArc⟩

/-- The actual truncated Ramanujan series, taking its real component. -/
def paperSingularSeries (X : ℝ) (N : ℕ) : ℝ :=
  (∑ h ∈ paperMajorDenominators X,
    paperArcCoefficient h ^ 2 *
      ∑ a ∈ paperMajorNumerators h, paperPhase (-(N : ℝ) / (h : ℝ)) (a : ℝ)).re

end GoldbachAudit.PaperA
