import PaperAArcIntegrals
import GoldbachAudit.PaperAPrimeSum

/-! Actual major-arc geometry and the paper's 37^2 to 15 numerical budget. -/

noncomputable section

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperDenominatorCutoff_le_small_sqrt {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    (⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (9 / 10000 : ℝ) * Real.sqrt X := by
  have hX0 : 0 < X := by linarith
  have hSixth : (10000 / 9 : ℝ) ≤ X ^ (1 / 6 : ℝ) := by
    rw [show (1 / 6 : ℝ) = (6 : ℝ)⁻¹ by norm_num]
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 10000 / 9)
      hX0.le (by norm_num : (0 : ℝ) < 6)).mpr
    norm_num [Real.rpow_natCast]
    linarith
  have hProd : X ^ (1 / 3 : ℝ) * X ^ (1 / 6 : ℝ) = Real.sqrt X := by
    rw [← Real.rpow_add hX0]
    norm_num [Real.sqrt_eq_rpow]
  have hmul := mul_le_mul_of_nonneg_left hSixth (Real.rpow_nonneg hX0.le (1 / 3 : ℝ))
  rw [hProd] at hmul
  have hfloor : (⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ X ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  nlinarith only [hmul, hfloor]

theorem paperSqrtFloor_ge_fraction {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    (999 / 1000 : ℝ) * Real.sqrt X ≤ (⌊Real.sqrt X⌋₊ : ℝ) := by
  have hroot : (1000 : ℝ) ≤ Real.sqrt X := by
    apply (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ X)).mpr
    norm_num
    linarith
  have hfloor := Nat.sub_one_lt_floor (Real.sqrt X)
  linarith

theorem paperMajorArc_scalar_budget {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    (37 : ℝ) ^ 2 * ((⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) +
      X / (100 * (⌊Real.sqrt X⌋₊ : ℝ))) ≤ 15 * Real.sqrt X := by
  have hX0 : 0 < X := by linarith
  have hH := paperDenominatorCutoff_le_small_sqrt hX
  have hQ := paperSqrtFloor_ge_fraction hX
  have hroot : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hQ0 : (0 : ℝ) < (⌊Real.sqrt X⌋₊ : ℝ) := by nlinarith only [hQ, hroot]
  have hdiv : X / (100 * (⌊Real.sqrt X⌋₊ : ℝ)) ≤ (10 / 999 : ℝ) * Real.sqrt X := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left hQ hroot.le
    have hsq := Real.sq_sqrt hX0.le
    nlinarith only [hmul, hsq]
  nlinarith only [hH, hdiv, hroot]

theorem paperMajorArc_radial_cost {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    {h : ℕ} (hh : h ∈ paperMajorDenominators X) {beta : ℝ}
    (hBeta : |beta| ≤ paperArcRadius X h) :
    (37 : ℝ) ^ 2 * ((h : ℝ) * (1 + X * |beta|)) ≤ 15 * Real.sqrt X := by
  have hX0 : 0 < X := by linarith
  have hp : (0 : ℝ) < h := Nat.cast_pos.mpr (paperMajorDenominator_pos hh)
  have hQ : (0 : ℝ) < (⌊Real.sqrt X⌋₊ : ℝ) := by
    have hfrac := paperSqrtFloor_ge_fraction hX
    have hroot := Real.sqrt_pos.mpr hX0
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hBeta (by positivity : (0 : ℝ) ≤ (h : ℝ) * X)
  have hEq : (h : ℝ) * X * paperArcRadius X h = X / (100 * (⌊Real.sqrt X⌋₊ : ℝ)) := by
    unfold paperArcRadius
    field_simp
  rw [hEq] at hmul
  have hH : (h : ℝ) ≤ (⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) :=
    Nat.cast_le.mpr (Finset.mem_Icc.mp hh).2
  have hScalar := paperMajorArc_scalar_budget hX
  nlinarith only [hmul, hH, hScalar]

/-- The numerical and geometric part of the actual major-arc estimate.
The uniform local analytic estimate is explicitly retained as its input. -/
theorem paperMajorArc_bound_of_local_estimate {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (hLocal : ∀ h ∈ paperMajorDenominators X, ∀ a ∈ paperMajorNumerators h,
      ∀ x : AddCircle (1 : ℝ),
        |paperArcCoordinate (x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)))| ≤ paperArcRadius X h →
        ‖mangoldtSum X x - paperArcCoefficient h * paperContinuousTerm X
          (paperArcCoordinate (x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ))))‖ ^ 2 ≤
        (37 : ℝ) ^ 2 * ((h : ℝ) * (1 + X *
          |paperArcCoordinate (x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)))|)) *
            (X * Real.log X ^ 2)) :
    ∀ x ∈ paperMajorArcs X, ‖mangoldtSum X x - paperMajorModel X x‖ ^ 2 ≤
      15 * (X * Real.sqrt X * Real.log X ^ 2) := by
  intro x hx
  obtain ⟨h, hh, a, ha, hArc⟩ := hx
  rw [paperMajorModel_eq_arcTerm (by linarith) hh ha hArc]
  have hBound := hLocal h hh a ha x hArc
  have hCost := mul_le_mul_of_nonneg_right (paperMajorArc_radial_cost hX hh hArc)
    (by positivity : (0 : ℝ) ≤ X * Real.log X ^ 2)
  nlinarith only [hBound, hCost]

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperMajorArc_scalar_budget
#print axioms GoldbachAudit.PaperA.paperMajorArc_bound_of_local_estimate
