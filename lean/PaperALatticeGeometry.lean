import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The actual two-dimensional lattice and diamond in Paper A. The fundamental
domain and the diamond area are computed using real Lebesgue measure.
-/

noncomputable section

open MeasureTheory Set Submodule Module
open scoped BigOperators Matrix

set_option autoImplicit false

namespace GoldbachAudit.PaperA

abbrev PaperLatticePlane := Fin 2 → ℝ

def paperLatticeMap (alpha X : ℝ) : PaperLatticePlane →ₗ[ℝ] PaperLatticePlane :=
  Matrix.toLin' !![1, 0; X * alpha, -X]

theorem paperLatticeMap_apply (alpha X : ℝ) (x : PaperLatticePlane) :
    paperLatticeMap alpha X x = ![x 0, X * (x 0 * alpha - x 1)] := by
  ext i
  fin_cases i <;> simp [paperLatticeMap, Matrix.toLin'_apply, Matrix.mulVec,
    Matrix.vecHead, Matrix.vecTail]; ring

theorem paperLatticeMap_det (alpha X : ℝ) :
    LinearMap.det (paperLatticeMap alpha X) = -X := by
  simp [paperLatticeMap, Matrix.det_fin_two]

def paperLatticeEquiv (alpha X : ℝ) (hX : 0 < X) : PaperLatticePlane ≃ₗ[ℝ] PaperLatticePlane :=
  (paperLatticeMap alpha X).equivOfDetNeZero (by rw [paperLatticeMap_det]; exact neg_ne_zero.mpr hX.ne')

def paperLatticeBasis (alpha X : ℝ) (hX : 0 < X) : Basis (Fin 2) ℝ PaperLatticePlane :=
  (Pi.basisFun ℝ (Fin 2)).map (paperLatticeEquiv alpha X hX)

theorem paperLatticeBasis_apply (alpha X : ℝ) (hX : 0 < X) (i : Fin 2) :
    paperLatticeBasis alpha X hX i = paperLatticeMap alpha X (Pi.basisFun ℝ (Fin 2) i) := rfl

theorem paperLatticeBasis_zero (alpha X : ℝ) (hX : 0 < X) :
    paperLatticeBasis alpha X hX 0 = ![1, X * alpha] := by
  rw [paperLatticeBasis_apply, paperLatticeMap_apply]
  ext i
  fin_cases i <;> simp

theorem paperLatticeBasis_one (alpha X : ℝ) (hX : 0 < X) :
    paperLatticeBasis alpha X hX 1 = ![0, -X] := by
  rw [paperLatticeBasis_apply, paperLatticeMap_apply]
  ext i
  fin_cases i <;> simp

/-- The actual sheared lattice has covolume X. -/
theorem paperLattice_fundamentalDomain_volume (alpha X : ℝ) (hX : 0 < X) :
    volume (ZSpan.fundamentalDomain (paperLatticeBasis alpha X hX)) = ENNReal.ofReal X := by
  rw [ZSpan.volume_fundamentalDomain]
  simp [Matrix.det_fin_two, paperLatticeBasis_zero, paperLatticeBasis_one, abs_of_pos hX]

def paperDiamondMap : PaperLatticePlane →ₗ[ℝ] PaperLatticePlane :=
  Matrix.toLin' !![1, 1; 1, -1]

theorem paperDiamondMap_apply (x : PaperLatticePlane) :
    paperDiamondMap x = ![x 0 + x 1, x 0 - x 1] := by
  ext i
  fin_cases i <;> simp [paperDiamondMap, Matrix.toLin'_apply, Matrix.mulVec,
    Matrix.vecHead, Matrix.vecTail]; ring

theorem paperDiamondMap_det : LinearMap.det paperDiamondMap = -2 := by
  norm_num [paperDiamondMap, Matrix.det_fin_two]

def paperDiamondBox (t : ℝ) : Set PaperLatticePlane :=
  Set.pi Set.univ (fun _ : Fin 2 => Icc (-t / 2) (t / 2))

def paperDiamond (t : ℝ) : Set PaperLatticePlane := paperDiamondMap '' paperDiamondBox t

theorem paperDiamond_symm (t : ℝ) : ∀ x ∈ paperDiamond t, -x ∈ paperDiamond t := by
  rintro x ⟨y, hy, rfl⟩
  refine ⟨-y, ?_, by simp only [map_neg]⟩
  intro i hi
  have h := hy i (mem_univ i)
  constructor <;> dsimp only [Pi.neg_apply] <;> linarith [h.1, h.2]

theorem paperDiamond_convex (t : ℝ) : Convex ℝ (paperDiamond t) :=
  (convex_pi (fun _ _ => convex_Icc _ _)).linear_image paperDiamondMap

theorem paperDiamond_compact (t : ℝ) : IsCompact (paperDiamond t) :=
  (isCompact_univ_pi (fun _ => isCompact_Icc)).image paperDiamondMap.continuous_of_finiteDimensional

theorem paperDiamondBox_volume {t : ℝ} (ht : 0 ≤ t) :
    volume (paperDiamondBox t) = ENNReal.ofReal (t ^ 2) := by
  rw [paperDiamondBox, volume_pi, Measure.pi_pi]
  have hlen : t / 2 - (-t / 2) = t := by ring
  simp only [Real.volume_Icc, hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow ht]

/-- The actual diamond has area 2t^2. -/
theorem paperDiamond_volume {t : ℝ} (ht : 0 ≤ t) :
    volume (paperDiamond t) = ENNReal.ofReal (2 * t ^ 2) := by
  rw [paperDiamond, volume.addHaar_image_linearMap, paperDiamondMap_det, paperDiamondBox_volume ht]
  norm_num

theorem paperDiamond_cost {t : ℝ} {x : PaperLatticePlane} (hx : x ∈ paperDiamond t) :
    |x 0| + |x 1| ≤ t := by
  obtain ⟨y, hy, rfl⟩ := hx
  have h0 := hy 0 (mem_univ 0)
  have h1 := hy 1 (mem_univ 1)
  rw [paperDiamondMap_apply]
  change |y 0 + y 1| + |y 0 - y 1| ≤ t
  by_cases hs : 0 ≤ y 0 + y 1 <;> by_cases hd : 0 ≤ y 0 - y 1
  · rw [abs_of_nonneg hs, abs_of_nonneg hd]
    linarith [h0.2]
  · rw [abs_of_nonneg hs, abs_of_neg (by linarith : y 0 - y 1 < 0)]
    linarith [h1.2]
  · rw [abs_of_neg (by linarith : y 0 + y 1 < 0), abs_of_nonneg hd]
    linarith [h1.1]
  · rw [abs_of_neg (by linarith : y 0 + y 1 < 0), abs_of_neg (by linarith : y 0 - y 1 < 0)]
    linarith [h0.1]

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperLattice_fundamentalDomain_volume
#print axioms GoldbachAudit.PaperA.paperDiamond_volume
