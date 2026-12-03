import PaperAArcGeometry
import PaperAContinuousTail
import GoldbachAudit.PaperALoss
import Mathlib.MeasureTheory.Group.Integral

/-!
Integral transport for the actual Paper A rational arcs. The unit circle's
normalized Haar measure is identified with Lebesgue measure on a fundamental
interval before bounding local model energy by its full real-line energy.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem paperArcCoordinate_coe_of_mem {t : ℝ}
    (ht : t ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    paperArcCoordinate (t : AddCircle (1 : ℝ)) = t := by
  exact AddCircle.equivIoc_coe_of_mem ht

/-- Exact Haar normalization and transport for the actual signed coordinate. -/
theorem paperArcCoordinate_integral (f : ℝ → E) :
    (∫ x : AddCircle (1 : ℝ), f (paperArcCoordinate x) ∂AddCircle.haarAddCircle) =
      ∫ t in Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1), f t := by
  rw [AddCircle.integral_haarAddCircle]
  simp only [inv_one, one_smul]
  rw [← AddCircle.integral_preimage (1 : ℝ) (-(1 / 2 : ℝ))]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change f (paperArcCoordinate (t : AddCircle (1 : ℝ))) = f t
  rw [paperArcCoordinate_coe_of_mem ht]

theorem paperArcCoordinate_translate_integral (f : ℝ → E)
    (c : AddCircle (1 : ℝ)) :
    (∫ x : AddCircle (1 : ℝ), f (paperArcCoordinate (x - c)) ∂AddCircle.haarAddCircle) =
      ∫ t in Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1), f t := by
  rw [integral_sub_right_eq_self (fun x => f (paperArcCoordinate x)) c]
  exact paperArcCoordinate_integral f

/-- Each actual arc term has integrable energy on the normalized circle. -/
theorem paperArcTerm_norm_square_integrable (X : ℝ) (h a : ℕ) :
    Integrable (fun x : AddCircle (1 : ℝ) => ‖paperArcTerm X h a x‖ ^ 2)
      AddCircle.haarAddCircle := by
  apply Integrable.of_bound ((paperArcTerm_measurable X h a).norm.pow_const 2).aestronglyMeasurable
    ((‖paperArcCoefficient h‖ * (3 * |X|)) ^ 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (paperArcTerm_norm X h a x)

/-- A single actual arc costs at most its coefficient squared times 13X/6. -/
theorem paperArcTerm_square_integral_le {X : ℝ} (hX : 0 < X) (h a : ℕ) :
    (∫ x : AddCircle (1 : ℝ), ‖paperArcTerm X h a x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      ‖paperArcCoefficient h‖ ^ 2 * (13 * X / 6) := by
  let s : Set ℝ := {t | |t| ≤ paperArcRadius X h}
  let g : ℝ → ℝ := fun t => ‖paperContinuousTerm X t‖ ^ 2
  have hs : MeasurableSet s := measurableSet_le continuous_abs.measurable measurable_const
  have hg : Integrable g := paperContinuousTerm_norm_square_integrable hX
  have hg0 : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall (fun t => sq_nonneg _)
  have hind : Integrable (s.indicator g) := hg.indicator hs
  have htransport :
      (∫ x : AddCircle (1 : ℝ), ‖paperArcTerm X h a x‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ‖paperArcCoefficient h‖ ^ 2 *
          ∫ t in Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1), s.indicator g t := by
    calc
      _ = ∫ x : AddCircle (1 : ℝ),
          ‖paperArcCoefficient h‖ ^ 2 * s.indicator g
            (paperArcCoordinate (x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ))))
              ∂AddCircle.haarAddCircle := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [paperArcTerm]
        split_ifs with hx
        · simp [s, g, hx, mul_pow]
        · simp [s, g, hx]
      _ = _ := by
        rw [integral_const_mul, paperArcCoordinate_translate_integral]
  rw [htransport]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ ∫ t : ℝ, s.indicator g t :=
      setIntegral_le_integral hind (Filter.Eventually.of_forall (fun t =>
        Set.indicator_nonneg (fun _ _ => sq_nonneg _) t))
    _ = ∫ t in s, g t := integral_indicator hs
    _ ≤ ∫ t : ℝ, g t := setIntegral_le_integral hg hg0
    _ = 13 * X / 6 := paperContinuousTerm_square_integral hX

theorem paperMajorNumerators_card (h : ℕ) :
    (paperMajorNumerators h).card = Nat.totient h := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [paperMajorNumerators, Finset.mem_filter]
  exact and_congr_right (fun _ => Nat.coprime_comm)

theorem paperArcCoefficient_totient_bound {h : ℕ} (hh : 0 < h) :
    (Nat.totient h : ℝ) * ‖paperArcCoefficient h‖ ^ 2 ≤ 1 / (Nat.totient h : ℝ) := by
  have hp : (0 : ℝ) < Nat.totient h := Nat.cast_pos.mpr (Nat.totient_pos.mpr hh)
  have hmu : |((ArithmeticFunction.moebius h : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := h))
  have hmusq : |((ArithmeticFunction.moebius h : ℤ) : ℝ)| ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (((ArithmeticFunction.moebius h : ℤ) : ℝ))]
  simp only [paperArcCoefficient, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hp, div_pow]
  apply (le_div_iff₀ hp).mpr
  field_simp
  nlinarith

/-- Actual model energy, with no arc-transport or arithmetic-sum premise. -/
theorem paperMajorModel_square_integral_le_sum {X : ℝ} (hX : 4 ≤ X) :
    (∫ x : AddCircle (1 : ℝ), ‖paperMajorModel X x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (13 * X / 6) * ∑ h ∈ paperMajorDenominators X, 1 / (Nat.totient h : ℝ) := by
  have hX0 : 0 < X := by linarith
  have hLoc (h a : ℕ) := paperArcTerm_norm_square_integrable X h a
  calc
    _ = ∫ x : AddCircle (1 : ℝ),
        ∑ h ∈ paperMajorDenominators X, ∑ a ∈ paperMajorNumerators h,
          ‖paperArcTerm X h a x‖ ^ 2 ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards with x
      exact paperMajorModel_norm_pow_eq_sum hX 2 (by norm_num) x
    _ = ∑ h ∈ paperMajorDenominators X, ∑ a ∈ paperMajorNumerators h,
        ∫ x : AddCircle (1 : ℝ), ‖paperArcTerm X h a x‖ ^ 2 ∂AddCircle.haarAddCircle := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro h hh
        exact integral_finsetSum _ (fun a _ => hLoc h a)
      · intro h hh
        exact integrable_finsetSum _ (fun a _ => hLoc h a)
    _ ≤ ∑ h ∈ paperMajorDenominators X, ∑ _a ∈ paperMajorNumerators h,
        ‖paperArcCoefficient h‖ ^ 2 * (13 * X / 6) := by
      apply Finset.sum_le_sum
      intro h hh
      exact Finset.sum_le_sum (fun a _ => paperArcTerm_square_integral_le hX0 h a)
    _ = (13 * X / 6) * ∑ h ∈ paperMajorDenominators X,
        (Nat.totient h : ℝ) * ‖paperArcCoefficient h‖ ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, paperMajorNumerators_card, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun h hh => paperArcCoefficient_totient_bound
        (paperMajorDenominator_pos hh))) (by positivity)

theorem paperScale_log_ge_42 {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    42 ≤ Real.log X := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  apply (Real.le_log_iff_exp_le hX0).mpr
  have he : Real.exp 1 ≤ (68 / 25 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc
    Real.exp 42 = (Real.exp 1) ^ 42 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (68 / 25 : ℝ) ^ 42 := pow_le_pow_left₀ (Real.exp_pos 1).le he 42
    _ ≤ (2 * 10 ^ 18 : ℝ) := by norm_num
    _ ≤ X := hX

theorem paperDenominatorCutoff_log_le {X : ℝ} (hX : 1 ≤ X) :
    Real.log (⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ Real.log X / 3 := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hH : (0 : ℝ) < (⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Nat.floor_pos.mpr
    exact Real.one_le_rpow hX (by norm_num)
  calc
    _ ≤ Real.log (X ^ (1 / 3 : ℝ)) :=
      Real.log_le_log hH (Nat.floor_le (by positivity))
    _ = Real.log X / 3 := by rw [Real.log_rpow hX0]; ring

/-- The numerical energy budget at the paper's original real threshold. -/
theorem paperMajorModel_energy_scalar_budget {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    (13 * X / 6) * (Real.exp 1 * (1 + Real.log X / 3)) ≤
      (211 / 100 : ℝ) * (X * Real.log X) := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hlog := paperScale_log_ge_42 hX
  have he : Real.exp 1 ≤ (68 / 25 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc
    _ ≤ (13 * X / 6) * ((68 / 25 : ℝ) * (1 + Real.log X / 3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right he (by linarith)
    _ ≤ _ := by
      have hscaled := mul_le_mul_of_nonneg_left hlog hX0.le
      nlinarith only [hscaled, hX0]

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperArcCoordinate_integral
#print axioms GoldbachAudit.PaperA.paperArcTerm_square_integral_le
#print axioms GoldbachAudit.PaperA.paperMajorModel_square_integral_le_sum
