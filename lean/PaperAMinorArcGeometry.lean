import PaperARationalCharacterActual
import PaperAMinorModelSmall
import Mathlib.Analysis.Normed.Group.AddCircle

noncomputable section
open Set
set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperArcCoordinate_abs_le (t : ℝ) :
    |paperArcCoordinate (t : AddCircle (1 : ℝ))| ≤ |t| := by
  have hMem := (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (t : AddCircle (1 : ℝ))).property
  have hBound : |paperArcCoordinate (t : AddCircle (1 : ℝ))| ≤ (1 : ℝ) / 2 := by
    apply abs_le.mpr
    change -(1 / 2 : ℝ) ≤ _ ∧ _ ≤ 1 / 2
    constructor <;> dsimp [paperArcCoordinate] <;> linarith [hMem.1, hMem.2]
  have hNorm : ‖((paperArcCoordinate (t : AddCircle (1 : ℝ)) : ℝ) : AddCircle (1 : ℝ))‖ =
      |paperArcCoordinate (t : AddCircle (1 : ℝ))| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).2 (by simpa using hBound)
  rw [← hNorm, paperArcCoordinate_coe]
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (m := t) (S := AddSubgroup.zmultiples (1 : ℝ)))

theorem paperIntegerCenter_has_reduced_numerator {h : ℕ} (hh : 0 < h)
    (A : ℤ) (hCop : A.natAbs.Coprime h) :
    ∃ a ∈ paperMajorNumerators h,
      (((A : ℝ) / h : ℝ) : AddCircle (1 : ℝ)) =
        (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)) := by
  let : NeZero h := ⟨hh.ne'⟩
  obtain ⟨u, hu⟩ := paperIntUnit_exists (-A) (by simpa using hCop)
  simp only [Int.cast_neg, neg_neg] at hu
  let a : ℕ := (u : ZMod h).val
  have hA : (a : ZMod h) = (A : ZMod h) := by
    rw [show (a : ZMod h) = (u : ZMod h) by exact ZMod.natCast_zmod_val _]
    exact hu
  have hCoprime : a.Coprime h := (ZMod.isUnit_iff_coprime a h).mp (by
    rw [show (a : ZMod h) = (u : ZMod h) by exact ZMod.natCast_zmod_val _]
    exact u.isUnit)
  have hMem : a ∈ paperMajorNumerators h :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt (u : ZMod h)), hCoprime⟩
  refine ⟨a, hMem, ?_⟩
  have hDiv : (h : ℤ) ∣ A - (a : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (a : ℤ) A h).mp (by simpa using hA)
  obtain ⟨m, hm⟩ := hDiv
  have hmR : (A : ℝ) - (a : ℝ) = (h : ℝ) * (m : ℝ) := by exact_mod_cast hm
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).2
  refine ⟨m, ?_⟩
  simp only [zsmul_eq_mul, mul_one]
  have hp : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp
  linarith

theorem paperMinor_small_denominator_beta {X : ℝ} {x : AddCircle (1 : ℝ)}
    (hx : x ∉ paperMajorArcs X) {h : ℕ} (hh : h ∈ paperMajorDenominators X)
    (A : ℤ) (hCop : A.natAbs.Coprime h) {beta : ℝ}
    (hCenter : ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) = x) :
    paperArcRadius X h < |beta| := by
  obtain ⟨a, ha, hA⟩ := paperIntegerCenter_has_reduced_numerator (paperMajorDenominator_pos hh) A hCop
  have hDifference : x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)) =
      (beta : AddCircle (1 : ℝ)) := by
    rw [← hA, ← hCenter, AddCircle.coe_add]
    abel
  by_contra hNot
  have hBeta : |beta| ≤ paperArcRadius X h := le_of_not_gt hNot
  apply hx
  refine ⟨h, hh, a, ha, ?_⟩
  rw [hDifference]
  exact (paperArcCoordinate_abs_le beta).trans hBeta

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperMinor_small_denominator_beta
#print axioms GoldbachAudit.PaperA.paperMinor_small_denominator_beta
