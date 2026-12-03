import PaperAArcFourier

/-! Conjugate pairing for the actual reduced rational sums in Paper A. -/

noncomputable section

open scoped BigOperators ComplexConjugate

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperNumeratorReflect (h a : ℕ) : ℕ := if a = 0 then 0 else h - a

theorem paperNumeratorReflect_mem {h a : ℕ} (ha : a ∈ paperMajorNumerators h) :
    paperNumeratorReflect h a ∈ paperMajorNumerators h := by
  have ha0 := Finset.mem_filter.mp ha
  have haLt : a < h := Finset.mem_range.mp ha0.1
  by_cases haZ : a = 0
  · simpa [paperNumeratorReflect, haZ] using ha
  · apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      simp only [paperNumeratorReflect, ite_eq_right haZ]
      omega
    · simpa [paperNumeratorReflect, haZ] using
        (Nat.coprime_self_sub_left haLt.le).mpr ha0.2

theorem paperNumeratorReflect_involution {h a : ℕ} (ha : a ∈ paperMajorNumerators h) :
    paperNumeratorReflect h (paperNumeratorReflect h a) = a := by
  have haLt : a < h := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  unfold paperNumeratorReflect
  split_ifs <;> omega

theorem paperNumeratorReflect_center {h a : ℕ} (ha : a ∈ paperMajorNumerators h) :
    ((((paperNumeratorReflect h a : ℕ) : ℝ) / h : ℝ) : AddCircle (1 : ℝ)) =
      -(((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)) := by
  have haLt : a < h := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have hp : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases haZ : a = 0
  · simp [paperNumeratorReflect, haZ]
  · have heq : ((paperNumeratorReflect h a : ℕ) : ℝ) / h = 1 - (a : ℝ) / h := by
      rw [paperNumeratorReflect, ite_eq_right haZ, Nat.cast_sub haLt.le, sub_div, div_self hp]
    rw [heq, AddCircle.coe_sub, AddCircle.coe_period, zero_sub]

theorem paperRationalPhase_eq_fourier (n : ℤ) (h a : ℕ) :
    paperPhase (-(n : ℝ) / h) a =
      fourier (-n) (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)) := by
  rw [paperFourier_coe_eq_phase]
  simp only [Int.cast_neg]
  unfold paperPhase
  congr 1
  push_cast
  ring

theorem paperNumeratorReflect_phase {h a : ℕ} (ha : a ∈ paperMajorNumerators h) (n : ℤ) :
    conj (paperPhase (-(n : ℝ) / h) a) =
      paperPhase (-(n : ℝ) / h) (paperNumeratorReflect h a) := by
  rw [paperRationalPhase_eq_fourier, paperRationalPhase_eq_fourier,
    paperNumeratorReflect_center ha]
  simp only [fourier_apply, zsmul_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

theorem paperRamanujanSum_conj (h : ℕ) (n : ℤ) :
    conj (∑ a ∈ paperMajorNumerators h, paperPhase (-(n : ℝ) / h) a) =
      ∑ a ∈ paperMajorNumerators h, paperPhase (-(n : ℝ) / h) a := by
  rw [map_sum]
  exact Finset.sum_nbij' (paperNumeratorReflect h) (paperNumeratorReflect h)
    (fun a ha => paperNumeratorReflect_mem ha)
    (fun a ha => paperNumeratorReflect_mem ha)
    (fun a ha => paperNumeratorReflect_involution ha)
    (fun a ha => paperNumeratorReflect_involution ha)
    (fun a ha => paperNumeratorReflect_phase ha n)

/-- The complex finite model series is exactly its real-valued definition. -/
theorem paperSingularSeries_complex_eq (X : ℝ) (N : ℕ) :
    (∑ h ∈ paperMajorDenominators X,
      paperArcCoefficient h ^ 2 * ∑ a ∈ paperMajorNumerators h,
        paperPhase (-(N : ℝ) / h) a) = (paperSingularSeries X N : ℂ) := by
  let S : ℂ := ∑ h ∈ paperMajorDenominators X,
      paperArcCoefficient h ^ 2 * ∑ a ∈ paperMajorNumerators h,
        paperPhase (-(N : ℝ) / h) a
  have hConj : conj S = S := by
    dsimp [S]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [map_mul, map_pow]
    have hcoef : conj (paperArcCoefficient h) = paperArcCoefficient h := by
      simp only [paperArcCoefficient, Complex.conj_ofReal]
    rw [hcoef]
    congr 1
    simpa only [Int.cast_natCast] using paperRamanujanSum_conj h (N : ℤ)
  change S = (S.re : ℂ)
  exact (Complex.conj_eq_iff_re.mp hConj).symm

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperSingularSeries_complex_eq
