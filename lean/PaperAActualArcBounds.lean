import PaperAActualRationalArcs
import PaperAMajorArcBudget
import PaperAMinorArcGeometry
import PaperALatticeApproximation

/-! GRH supplies both actual arc inputs of the exception theorem. -/

noncomputable section
set_option autoImplicit false
namespace GoldbachAudit.PaperA

theorem paperMinorArc_scalar_rounding :
    ((37 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) + 1 / 10) ^ 2 < 1945 := by
  have hr : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (118921 / 100000 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    apply (Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 4)).2
    norm_num [Real.rpow_natCast]
  have hNonneg : 0 ≤ (37 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) + 1 / 10 := by positivity
  have hBound : (37 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) + 1 / 10 ≤
      (37 : ℝ) * (118921 / 100000) + 1 / 10 := by linarith
  have hSquare := pow_le_pow_left₀ hNonneg hBound 2
  norm_num at hSquare ⊢
  linarith

theorem paperLattice_sqrt_radial_bound {X : ℝ} (hX : 0 < X) {h : ℕ} {beta : ℝ}
    (hScale : (h : ℝ) * (1 + X * |beta|) ≤ Real.sqrt (2 * X)) :
    Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
  have hScaled := mul_le_mul_of_nonneg_left hScale hX.le
  have hRoot := Real.sqrt_le_sqrt hScaled
  have hIdentity : Real.sqrt (X * Real.sqrt (2 * X)) =
      (2 : ℝ) ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_mul hX.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 2 * X)]
    norm_num only [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hX.le]
    have hp : X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) = X ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hX]
      norm_num
    calc
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by rw [hp]
  rw [hIdentity] at hRoot
  convert hRoot using 1
  congr 1
  ring

theorem paperMajorArc_bound_under_grh {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRH) :
    ∀ x ∈ paperMajorArcs X, ‖mangoldtSum X x - paperMajorModel X x‖ ^ 2 ≤
      15 * (X * Real.sqrt X * Real.log X ^ 2) := by
  have hX0 : 0 < X := by linarith
  have hLog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  apply paperMajorArc_bound_of_local_estimate hX
  intro h hh a ha x hArc
  let beta := paperArcCoordinate (x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)))
  have hh0 := paperMajorDenominator_pos hh
  have hCop : (a : ℤ).natAbs.Coprime h := by
    simpa only [Int.natAbs_natCast] using (Finset.mem_filter.mp ha).2
  have hCost := paperMajorArc_radial_cost hX hh hArc
  have hRoot : Real.sqrt X ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt (by linarith)
  have hScale : (h : ℝ) * (1 + X * |beta|) ≤ Real.sqrt (2 * X) := by
    dsimp [beta]
    nlinarith [Real.sqrt_nonneg X]
  have hCenter : ((((a : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) = x := by
    rw [AddCircle.coe_add]
    change (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)) +
      (paperArcCoordinate (x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ))) : AddCircle (1 : ℝ)) = x
    rw [paperArcCoordinate_coe]
    abel
  have hLocal := (paperRationalArc_lattice_error_lt_thirtySeven hX grh hh0 (a : ℤ) hCop beta hScale).le
  simp only [Int.cast_natCast] at hLocal
  rw [hCenter] at hLocal
  have hSquare := pow_le_pow_left₀ (norm_nonneg _) hLocal 2
  have hRad : 0 ≤ (h : ℝ) * X * (1 + X * |beta|) := by positivity
  simp only [mul_pow, Real.sq_sqrt hRad] at hSquare
  dsimp [beta] at hSquare
  nlinarith only [hSquare]

theorem paperMinorArc_bound_under_grh {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRH) :
    ∀ x ∉ paperMajorArcs X, ‖mangoldtSum X x‖ ^ 2 ≤
      1945 * (X * Real.sqrt X * Real.log X ^ 2) := by
  intro x hx
  have hX0 : 0 < X := by linarith
  have hLog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  let alpha := paperArcCoordinate x
  obtain ⟨A, h, hh, hCop, hScale⟩ := paperLattice_approximation_D hX alpha
  let beta := alpha - (A : ℝ) / h
  have hCenter : ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) = x := by
    have he : (A : ℝ) / h + beta = alpha := by dsimp [beta]; ring
    rw [he]
    exact paperArcCoordinate_coe x
  have hLocal := (paperRationalArc_lattice_error_lt_thirtySeven hX grh hh A hCop beta hScale).le
  rw [hCenter] at hLocal
  have hModel : ‖paperArcCoefficient h * paperContinuousTerm X beta‖ ≤
      (1 / 10 : ℝ) * X ^ (3 / 4 : ℝ) * Real.log X := by
    by_cases hLarge : ⌊X ^ (1 / 3 : ℝ)⌋₊ < h
    · exact paperMinorModel_large_denominator hX hh hLarge beta
    · have hMem : h ∈ paperMajorDenominators X := Finset.mem_Icc.mpr ⟨hh, le_of_not_gt hLarge⟩
      exact paperMinorModel_small_denominator hX hMem
        (paperMinor_small_denominator_beta hx hMem A hCop hCenter)
  have hRoot := paperLattice_sqrt_radial_bound hX0 hScale
  have hNorm : ‖mangoldtSum X x‖ ≤
      ((37 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) + 1 / 10) * X ^ (3 / 4 : ℝ) * Real.log X := by
    calc
      _ ≤ ‖mangoldtSum X x - paperArcCoefficient h * paperContinuousTerm X beta‖ +
          ‖paperArcCoefficient h * paperContinuousTerm X beta‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (mangoldtSum X x - paperArcCoefficient h * paperContinuousTerm X beta)
          (paperArcCoefficient h * paperContinuousTerm X beta)
      _ ≤ 37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X +
          (1 / 10 : ℝ) * X ^ (3 / 4 : ℝ) * Real.log X := add_le_add hLocal hModel
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRoot
          (by norm_num : (0 : ℝ) ≤ 37)) hLog
        nlinarith only [h]
  have hSquare := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hPower : (X ^ (3 / 4 : ℝ)) ^ 2 = X * Real.sqrt X := by
    rw [← Real.rpow_mul_natCast hX0.le]
    rw [show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hX0, Real.rpow_one, ← Real.sqrt_eq_rpow]
  simp only [mul_pow, hPower] at hSquare
  have hCost := mul_le_mul_of_nonneg_right paperMinorArc_scalar_rounding.le
    (show 0 ≤ (X * Real.sqrt X) * Real.log X ^ 2 by positivity)
  nlinarith only [hSquare, hCost]

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperMajorArc_bound_under_grh
#print axioms GoldbachAudit.PaperA.paperMajorArc_bound_under_grh
#check GoldbachAudit.PaperA.paperMinorArc_bound_under_grh
#print axioms GoldbachAudit.PaperA.paperMinorArc_bound_under_grh
