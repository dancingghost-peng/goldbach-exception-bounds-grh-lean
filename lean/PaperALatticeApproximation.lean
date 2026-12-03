import PaperALatticeGeometry
import PaperAMajorArcBudget
import Mathlib.Data.Rat.Lemmas

/-! The genuine diamond lattice approximation, followed by primitive reduction. -/

noncomputable section

open MeasureTheory Set Submodule Module
open scoped BigOperators Matrix

set_option autoImplicit false

namespace GoldbachAudit.PaperA

/-- Minkowski applied to the actual lattice and its actual diamond area. -/
theorem paperLattice_raw {X : ℝ} (hX : 0 < X) (alpha : ℝ) :
    ∃ m a : ℤ, (m ≠ 0 ∨ a ≠ 0) ∧
      |(m : ℝ)| + X * |(m : ℝ) * alpha - (a : ℝ)| ≤ Real.sqrt (2 * X) := by
  let b := paperLatticeBasis alpha X hX
  let L : AddSubgroup PaperLatticePlane := (span ℤ (Set.range b)).toAddSubgroup
  have hFund := ZSpan.isAddFundamentalDomain' b volume
  have : Countable L := by
    change Countable (span ℤ (Set.range b))
    infer_instance
  have hDim : Module.finrank ℝ PaperLatticePlane = 2 := by
    simp [PaperLatticePlane, Module.finrank_fintype_fun_eq_card]
  have hArea : 2 * Real.sqrt (2 * X) ^ 2 = 4 * X := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * X)]
    ring
  have hVolume : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ PaperLatticePlane ≤
      volume (paperDiamond (Real.sqrt (2 * X))) := by
    rw [paperLattice_fundamentalDomain_volume, paperDiamond_volume (Real.sqrt_nonneg _), hDim, hArea]
    norm_num
    exact le_of_eq (mul_comm _ _)
  obtain ⟨x, hxNe, hxDiamond⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure hFund
      (paperDiamond_symm _) (paperDiamond_convex _) (paperDiamond_compact _) hVolume
  have hxMem : (x : PaperLatticePlane) ∈ span ℤ (Set.range b) := x.property
  obtain ⟨m, hm⟩ := (b.mem_span_iff_repr_mem ℤ (x : PaperLatticePlane)).mp hxMem 0
  obtain ⟨a, ha⟩ := (b.mem_span_iff_repr_mem ℤ (x : PaperLatticePlane)).mp hxMem 1
  have hRep := (b.sum_repr (x : PaperLatticePlane)).symm
  rw [Fin.sum_univ_two, ← hm, ← ha, paperLatticeBasis_zero, paperLatticeBasis_one] at hRep
  have hxForm : (x : PaperLatticePlane) = ![(m : ℝ), X * ((m : ℝ) * alpha - (a : ℝ))] := by
    rw [hRep]
    ext i
    fin_cases i <;> simp; ring
  have hNotBoth : m ≠ 0 ∨ a ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hxNe
    apply Subtype.ext
    rw [hxForm, hn.1, hn.2]
    simp
  refine ⟨m, a, hNotBoth, ?_⟩
  have hCost := paperDiamond_cost hxDiamond
  simpa [hxForm, abs_mul, abs_of_pos hX] using hCost

/-- At the paper's scales, a nonzero diamond point has nonzero horizontal coordinate. -/
theorem paperLattice_positive_horizontal {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (alpha : ℝ) :
    ∃ m a : ℤ, 0 < m ∧
      (m : ℝ) + X * |(m : ℝ) * alpha - (a : ℝ)| ≤ Real.sqrt (2 * X) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨m, a, hNe, hCost⟩ := paperLattice_raw hX0 alpha
  have hmNe : m ≠ 0 := by
    intro hm
    subst m
    have haNe : a ≠ 0 := hNe.resolve_left (by simp)
    have haAbs : (1 : ℝ) ≤ |(a : ℝ)| := by
      have hNat : 1 ≤ a.natAbs := Int.natAbs_pos.mpr haNe
      have hR : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast hNat
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hR
    have hLower := mul_le_mul_of_nonneg_left haAbs hX0.le
    have hUpper : X ≤ Real.sqrt (2 * X) := by
      simp only [Int.cast_zero, abs_zero, zero_mul, zero_sub, abs_neg, zero_add] at hCost
      linarith
    have hSq := (sq_le_sq₀ hX0.le (Real.sqrt_nonneg (2 * X))).mpr hUpper
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * X)] at hSq
    nlinarith
  by_cases hmPos : 0 < m
  · refine ⟨m, a, hmPos, ?_⟩
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmPos
    simpa only [abs_of_pos hmR] using hCost
  · have hmNeg : m < 0 := by omega
    refine ⟨-m, -a, by omega, ?_⟩
    have hmR : (m : ℝ) < 0 := by exact_mod_cast hmNeg
    have hNeg : (((-m : ℤ) : ℝ) * alpha - ((-a : ℤ) : ℝ)) =
        -((m : ℝ) * alpha - (a : ℝ)) := by push_cast; ring
    rw [hNeg, abs_neg, Int.cast_neg]
    simpa only [abs_of_neg hmR] using hCost

/-- Reduction of a positive-denominator approximation to its canonical coprime pair. -/
theorem paperLattice_primitive_reduction {X R alpha : ℝ} (hX : 0 ≤ X)
    {m a : ℤ} (hm : 0 < m)
    (hCost : (m : ℝ) + X * |(m : ℝ) * alpha - (a : ℝ)| ≤ R) :
    ∃ (a' : ℤ) (h : ℕ), 0 < h ∧ a'.natAbs.Coprime h ∧
      (h : ℝ) + X * |(h : ℝ) * alpha - (a' : ℝ)| ≤ R := by
  let q : ℚ := (a : ℚ) / (m : ℚ)
  obtain ⟨c, hA, hM⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den a hm.ne'
  change a = c * q.num at hA
  change m = c * (q.den : ℤ) at hM
  have hDen : (0 : ℤ) < q.den := Int.natCast_pos.mpr q.den_pos
  have hc : 0 < c := by nlinarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hcOne : (1 : ℝ) ≤ c := by exact_mod_cast (show (1 : ℤ) ≤ c by omega)
  have hAR : (a : ℝ) = (c : ℝ) * (q.num : ℝ) := by exact_mod_cast hA
  have hMR : (m : ℝ) = (c : ℝ) * (q.den : ℝ) := by exact_mod_cast hM
  have hAffine : (m : ℝ) * alpha - (a : ℝ) =
      (c : ℝ) * ((q.den : ℝ) * alpha - (q.num : ℝ)) := by rw [hAR, hMR]; ring
  rw [hAffine, abs_mul, abs_of_pos hcR, hMR] at hCost
  have hScaled : (c : ℝ) * ((q.den : ℝ) + X * |(q.den : ℝ) * alpha - (q.num : ℝ)|) ≤ R := by
    nlinarith only [hCost]
  have hNew0 : 0 ≤ (q.den : ℝ) + X * |(q.den : ℝ) * alpha - (q.num : ℝ)| := by positivity
  have hNew := mul_le_mul_of_nonneg_right hcOne hNew0
  simp only [one_mul] at hNew
  exact ⟨q.num, q.den, q.den_pos, q.reduced, hNew.trans hScaled⟩

/-- The exact diamond approximation required by Paper A, with a primitive rational center. -/
theorem paperLattice_approximation {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (alpha : ℝ) :
    ∃ (a : ℤ) (h : ℕ), 0 < h ∧ a.natAbs.Coprime h ∧
      (h : ℝ) + X * |(h : ℝ) * alpha - (a : ℝ)| ≤ Real.sqrt (2 * X) := by
  obtain ⟨m, a, hm, hCost⟩ := paperLattice_positive_horizontal hX alpha
  exact paperLattice_primitive_reduction (by linarith) hm hCost

/-- The same approximation in the hD notation used by the arc theorem. -/
theorem paperLattice_approximation_D {X : ℝ} (hX : (2 * 10 ^ 18 : ℝ) ≤ X) (alpha : ℝ) :
    ∃ (a : ℤ) (h : ℕ), 0 < h ∧ a.natAbs.Coprime h ∧
      (h : ℝ) * (1 + X * |alpha - (a : ℝ) / h|) ≤ Real.sqrt (2 * X) := by
  obtain ⟨a, h, hh, hcop, hCost⟩ := paperLattice_approximation hX alpha
  have hp : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hInside : (h : ℝ) * (alpha - (a : ℝ) / h) = (h : ℝ) * alpha - (a : ℝ) := by
    field_simp
  have hAbs := congrArg abs hInside
  rw [abs_mul, abs_of_pos hp] at hAbs
  refine ⟨a, h, hh, hcop, ?_⟩
  calc
    _ = (h : ℝ) + X * ((h : ℝ) * |alpha - (a : ℝ) / h|) := by ring
    _ = (h : ℝ) + X * |(h : ℝ) * alpha - (a : ℝ)| := by rw [hAbs]
    _ ≤ _ := hCost

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperLattice_approximation
#print axioms GoldbachAudit.PaperA.paperLattice_raw
#print axioms GoldbachAudit.PaperA.paperLattice_approximation
