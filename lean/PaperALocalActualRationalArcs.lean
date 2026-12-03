import PaperAActualRationalArcs
import PaperALocalPrimitiveErrors

/-! Actual rational arcs under bounded-conductor GRH, at every zero height. -/

noncomputable section

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperRationalArc_error_cost_under_grh_local {X : ℝ} (hX : 1 ≤ X)
    {h : ℕ} [NeZero h] (grh : PrimitiveDirichletGRHUpTo (h : ℝ))
    (A : ℤ) (hCop : A.natAbs.Coprime h) (beta : ℝ) :
    ‖mangoldtSum X ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ ≤
      Real.sqrt (Nat.totient h) *
        ((44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|)) *
          mellinLogBudget h (7 * (1 + X * |beta|))) +
        paperNonunitCost X h * (Real.sqrt (Nat.totient h) + 1) := by
  obtain ⟨a, ha⟩ := paperIntUnit_exists A hCop
  rw [← paperFiniteRationalSum_eq_mangoldtSum_int X beta a A ha]
  have hBound := paperRationalCharacter_error_of_primitive_bounds hX beta a
    (paperContinuousTerm X beta)
    (E := (44 + 32 * X ^ (-1 / 4 : ℝ)) * Real.sqrt (X * (1 + X * |beta|)) *
      mellinLogBudget h (7 * (1 + X * |beta|)))
    (by
      have hX0 : 0 < X := by linarith
      have hL := mellinLogBudget_ge_ten (q := h) (by positivity : 0 < 7 * (1 + X * |beta|))
      have hL0 : 0 ≤ mellinLogBudget h (7 * (1 + X * |beta|)) := by linarith
      exact mul_nonneg (by positivity) hL0)
    (paperFinitePrimitive_error_le_level_local hX grh beta)
  calc
    _ ≤ _ := hBound
    _ = _ := by ring

theorem paperRationalArc_error_lt_thirtySeven_local {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    {h : ℕ} (grh : PrimitiveDirichletGRHUpTo (h : ℝ)) (hh : 0 < h)
    (hhQ : h ≤ ⌊Real.sqrt X⌋₊) (A : ℤ) (hCop : A.natAbs.Coprime h)
    {beta : ℝ} (hBeta : |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) :
    ‖mangoldtSum X ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ <
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X := by
  have : NeZero h := ⟨hh.ne'⟩
  exact (paperRationalArc_error_cost_under_grh_local (by linarith) grh A hCop beta).trans_lt
    (by simpa only [paperNonunitCost] using
      (paperArc_total_scalar_budget_lt_thirtySeven (by linarith) hh hhQ (le_refl h) hBeta))

theorem paperRationalArc_lattice_error_lt_thirtySeven_local {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    {h : ℕ} (grh : PrimitiveDirichletGRHUpTo (h : ℝ)) (hh : 0 < h)
    (A : ℤ) (hCop : A.natAbs.Coprime h) (beta : ℝ)
    (hScale : (h : ℝ) * (1 + X * |beta|) ≤ Real.sqrt (2 * X)) :
    ‖mangoldtSum X ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ <
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X := by
  have : NeZero h := ⟨hh.ne'⟩
  exact (paperRationalArc_error_cost_under_grh_local (by linarith) grh A hCop beta).trans_lt
    (by simpa only [paperNonunitCost] using
      (paperLatticeArc_total_scalar_budget_for_beta hX hh (le_refl h) hScale))

theorem paperLocalConductorBound_of_radial_scale {X D : ℝ} (hD : 1 ≤ D)
    (h : ℕ) (hScale : (h : ℝ) * D ≤ Real.sqrt (2 * X)) :
    (h : ℝ) ≤ (⌊Real.sqrt (2 * X)⌋₊ : ℝ) := by
  have hhNat : h ≤ ⌊Real.sqrt (2 * X)⌋₊ :=
    Nat.le_floor (paperLatticeArc_denominator_scale hD h hScale)
  exact Nat.cast_le.mpr hhNat

theorem paperLocalConductorBound_at_least_one {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    (1 : ℝ) ≤ (⌊Real.sqrt (2 * X)⌋₊ : ℝ) := by
  have hNat : 1 ≤ ⌊Real.sqrt (2 * X)⌋₊ := by
    apply Nat.floor_pos.mpr
    apply (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ 2 * X)).mpr
    norm_num
    linarith
  exact_mod_cast hNat

theorem paperRationalArc_lattice_error_lt_thirtySeven_upTo {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRHUpTo (⌊Real.sqrt (2 * X)⌋₊ : ℝ))
    {h : ℕ} (hh : 0 < h) (A : ℤ) (hCop : A.natAbs.Coprime h) (beta : ℝ)
    (hScale : (h : ℝ) * (1 + X * |beta|) ≤ Real.sqrt (2 * X)) :
    ‖mangoldtSum X ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ <
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hD : 1 ≤ 1 + X * |beta| := le_add_of_nonneg_right (mul_nonneg hX0.le (abs_nonneg _))
  exact paperRationalArc_lattice_error_lt_thirtySeven_local hX
    (PrimitiveDirichletGRHUpTo.mono grh (paperLocalConductorBound_of_radial_scale hD h hScale))
    hh A hCop beta hScale

theorem paperRationalArc_error_lt_thirtySeven_upTo {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRHUpTo (⌊Real.sqrt (2 * X)⌋₊ : ℝ))
    {h : ℕ} (hh : 0 < h) (hhQ : h ≤ ⌊Real.sqrt X⌋₊)
    (A : ℤ) (hCop : A.natAbs.Coprime h) {beta : ℝ}
    (hBeta : |beta| ≤ 1 / ((h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ))) :
    ‖mangoldtSum X ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) -
      paperArcCoefficient h * paperContinuousTerm X beta‖ <
      37 * Real.sqrt ((h : ℝ) * X * (1 + X * |beta|)) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hSqrt : Real.sqrt X ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt (by linarith)
  have hFloor : (⌊Real.sqrt X⌋₊ : ℝ) ≤ (⌊Real.sqrt (2 * X)⌋₊ : ℝ) :=
    Nat.cast_le.mpr (Nat.floor_mono hSqrt)
  have hBound : (h : ℝ) ≤ (⌊Real.sqrt (2 * X)⌋₊ : ℝ) := (Nat.cast_le.mpr hhQ).trans hFloor
  exact paperRationalArc_error_lt_thirtySeven_local hX
    (PrimitiveDirichletGRHUpTo.mono grh hBound) hh hhQ A hCop hBeta

theorem paperMangoldtSum_energy_budget_under_conductor_bound {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (grh : PrimitiveDirichletGRHUpTo (⌊Real.sqrt (2 * X)⌋₊ : ℝ)) :
    (∫ x : AddCircle (1 : ℝ), ‖mangoldtSum X x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (89 / 40 : ℝ) * (X * Real.log X) :=
  paperMangoldtSum_energy_budget_under_grh_local hX
    (PrimitiveDirichletGRHUpTo.one grh (paperLocalConductorBound_at_least_one hX))

end GoldbachAudit.PaperA
