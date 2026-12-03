import GoldbachAudit.PaperAMajorModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
Geometric separation of the actual reduced rational major arcs of Paper A.
All radii and circle coordinates below are the definitions used by the
actual major-arc model. No analytic or separation hypothesis is assumed.
-/

noncomputable section

open Set

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperArcCoordinate_coe (x : AddCircle (1 : ℝ)) :
    (paperArcCoordinate x : AddCircle (1 : ℝ)) = x := by
  exact AddCircle.coe_equivIoc

/-- The numerical separation margin is already valid for X >= 4. -/
theorem paperMajorDenominators_separation {X : ℝ} (hX : 4 ≤ X)
    {h h' : ℕ} (hh : h ∈ paperMajorDenominators X)
    (hh' : h' ∈ paperMajorDenominators X) :
    (h : ℝ) + (h' : ℝ) < 100 * (⌊Real.sqrt X⌋₊ : ℝ) := by
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hroot : (2 : ℝ) ≤ Real.sqrt X := by
    exact (Real.le_sqrt (by norm_num) hX0).2 (by norm_num at *; linarith)
  have hcuberoot : X ^ (1 / 3 : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hhmax : (h : ℝ) ≤ Real.sqrt X := by
    have hnat : h ≤ ⌊X ^ (1 / 3 : ℝ)⌋₊ := (Finset.mem_Icc.mp hh).2
    exact (Nat.cast_le.mpr hnat).trans ((Nat.floor_le (by positivity)).trans hcuberoot)
  have hh'max : (h' : ℝ) ≤ Real.sqrt X := by
    have hnat : h' ≤ ⌊X ^ (1 / 3 : ℝ)⌋₊ := (Finset.mem_Icc.mp hh').2
    exact (Nat.cast_le.mpr hnat).trans ((Nat.floor_le (by positivity)).trans hcuberoot)
  have hfloor := Nat.sub_one_lt_floor (Real.sqrt X)
  linarith

theorem paperMajorDenominator_pos {X : ℝ} {h : ℕ}
    (hh : h ∈ paperMajorDenominators X) : 0 < h :=
  (Finset.mem_Icc.mp hh).1

/-- The sum of the actual two radii is below the rational spacing. -/
theorem paperArcRadius_add_lt {X : ℝ} (hX : 4 ≤ X)
    {h h' : ℕ} (hh : h ∈ paperMajorDenominators X)
    (hh' : h' ∈ paperMajorDenominators X) :
    paperArcRadius X h + paperArcRadius X h' < 1 / ((h : ℝ) * (h' : ℝ)) := by
  have hp : (0 : ℝ) < h := Nat.cast_pos.mpr (paperMajorDenominator_pos hh)
  have hp' : (0 : ℝ) < h' := Nat.cast_pos.mpr (paperMajorDenominator_pos hh')
  have hQ : (0 : ℝ) < (⌊Real.sqrt X⌋₊ : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Nat.floor_pos.mpr
    apply (Real.le_sqrt (by norm_num) (by linarith)).2
    norm_num
    linarith
  have hsep := paperMajorDenominators_separation hX hh hh'
  unfold paperArcRadius
  have heq : 1 / (100 * (h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ)) +
      1 / (100 * (h' : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ)) =
      ((h : ℝ) + h') / (100 * (⌊Real.sqrt X⌋₊ : ℝ) * ((h : ℝ) * h')) := by
    field_simp
    ring
  rw [heq]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have hmul := mul_lt_mul_of_pos_right hsep (mul_pos hp hp')
  nlinarith only [hmul]

/-- An integer whose real absolute value is below one is zero. -/
private theorem int_eq_zero_of_abs_cast_lt_one {n : ℤ} (hn : |(n : ℝ)| < 1) : n = 0 := by
  have hp : n < 1 := by exact_mod_cast (abs_lt.mp hn).2
  have hm : -1 < n := by exact_mod_cast (abs_lt.mp hn).1
  omega

/-- Circular rational points have spacing at least 1/(h h'). -/
theorem paperRationalCenter_eq_of_near {h h' a a' : ℕ}
    (hh : 0 < h) (hh' : 0 < h') {t : ℝ}
    (hmod : (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)) -
      (((a' : ℝ) / h' : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)))
    (ht : |t| < 1 / ((h : ℝ) * h')) : t = 0 := by
  have hp : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hp' : (0 : ℝ) < h' := Nat.cast_pos.mpr hh'
  have hz : ((((a : ℝ) / h - (a' : ℝ) / h' - t) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, hmod, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  have hn' : (n : ℝ) = (a : ℝ) / h - (a' : ℝ) / h' - t := by
    simpa only [zsmul_eq_mul, mul_one] using hn
  let r : ℤ := (a : ℤ) * h' - (a' : ℤ) * h - n * h * h'
  have hr : (r : ℝ) = (h : ℝ) * h' * t := by
    calc
      (r : ℝ) = (h : ℝ) * h' * ((a : ℝ) / h - (a' : ℝ) / h' - n) := by
        dsimp [r]
        push_cast
        field_simp
      _ = (h : ℝ) * h' * t := by rw [show (a : ℝ) / h - (a' : ℝ) / h' - n = t by linarith]
  have hrabs : |(r : ℝ)| < 1 := by
    rw [hr, abs_mul, abs_of_pos (mul_pos hp hp')]
    have ht' := (lt_div_iff₀ (mul_pos hp hp')).mp ht
    nlinarith only [ht']
  have hr0 := int_eq_zero_of_abs_cast_lt_one hrabs
  rw [hr0, Int.cast_zero] at hr
  exact (mul_eq_zero.mp hr.symm).resolve_left (ne_of_gt (mul_pos hp hp'))

/-- Reduced rational representatives in [0,1) are unique. -/
theorem paperMajorNumerators_unique {h h' a a' : ℕ}
    (hh : 0 < h) (hh' : 0 < h')
    (ha : a ∈ paperMajorNumerators h) (ha' : a' ∈ paperMajorNumerators h')
    (hmod : (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)) =
      (((a' : ℝ) / h' : ℝ) : AddCircle (1 : ℝ))) :
    h = h' ∧ a = a' := by
  have ha0 := Finset.mem_filter.mp ha
  have ha'0 := Finset.mem_filter.mp ha'
  have haLt : a < h := Finset.mem_range.mp ha0.1
  have ha'Lt : a' < h' := Finset.mem_range.mp ha'0.1
  have hp : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hp' : (0 : ℝ) < h' := Nat.cast_pos.mpr hh'
  have hmem : (a : ℝ) / h ∈ Ico (0 : ℝ) (0 + 1) := by
    constructor
    · positivity
    · rw [zero_add, div_lt_one hp]
      exact_mod_cast haLt
  have hmem' : (a' : ℝ) / h' ∈ Ico (0 : ℝ) (0 + 1) := by
    constructor
    · positivity
    · rw [zero_add, div_lt_one hp']
      exact_mod_cast ha'Lt
  have hfrac : (a : ℝ) / h = (a' : ℝ) / h' :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hmem hmem').mp hmod
  have hcross : a * h' = a' * h := by
    exact_mod_cast (div_eq_div_iff hp.ne' hp'.ne').mp hfrac
  have hd : h ∣ h' := by
    apply ha0.2.symm.dvd_mul_right.mp
    exact ⟨a', by nlinarith [hcross]⟩
  have hd' : h' ∣ h := by
    apply ha'0.2.symm.dvd_mul_right.mp
    exact ⟨a, by nlinarith [hcross]⟩
  have heq : h = h' := Nat.dvd_antisymm hd hd'
  refine ⟨heq, ?_⟩
  subst h'
  exact Nat.eq_of_mul_eq_mul_right hh hcross

/-- Two actual local major arcs cannot meet unless their labels agree. -/
theorem paperMajorArcs_disjoint {X : ℝ} (hX : 4 ≤ X)
    {h h' a a' : ℕ} (hh : h ∈ paperMajorDenominators X)
    (hh' : h' ∈ paperMajorDenominators X)
    (ha : a ∈ paperMajorNumerators h) (ha' : a' ∈ paperMajorNumerators h')
    {x : AddCircle (1 : ℝ)}
    (hx : |paperArcCoordinate (x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)))| ≤
      paperArcRadius X h)
    (hx' : |paperArcCoordinate (x - (((a' : ℝ) / h' : ℝ) : AddCircle (1 : ℝ)))| ≤
      paperArcRadius X h') :
    (h, a) = (h', a') := by
  let beta := paperArcCoordinate (x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)))
  let beta' := paperArcCoordinate (x - (((a' : ℝ) / h' : ℝ) : AddCircle (1 : ℝ)))
  have hb : (beta : AddCircle (1 : ℝ)) =
      x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)) := paperArcCoordinate_coe _
  have hb' : (beta' : AddCircle (1 : ℝ)) =
      x - (((a' : ℝ) / h' : ℝ) : AddCircle (1 : ℝ)) := paperArcCoordinate_coe _
  have hmod : (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)) -
      (((a' : ℝ) / h' : ℝ) : AddCircle (1 : ℝ)) =
      (beta' - beta : ℝ) := by
    rw [AddCircle.coe_sub, hb', hb]
    abel
  have hnear : |beta' - beta| < 1 / ((h : ℝ) * h') := by
    calc
      |beta' - beta| ≤ |beta'| + |beta| := abs_sub _ _
      _ ≤ paperArcRadius X h' + paperArcRadius X h := add_le_add hx' hx
      _ < 1 / ((h' : ℝ) * h) := paperArcRadius_add_lt hX hh' hh
      _ = 1 / ((h : ℝ) * h') := by rw [mul_comm]
  have hzero := paperRationalCenter_eq_of_near
    (paperMajorDenominator_pos hh) (paperMajorDenominator_pos hh') hmod hnear
  rw [hzero, AddCircle.coe_zero, sub_eq_zero] at hmod
  obtain ⟨heq, heqa⟩ := paperMajorNumerators_unique
    (paperMajorDenominator_pos hh) (paperMajorDenominator_pos hh') ha ha' hmod
  exact Prod.ext heq heqa

/-- On any one actual arc, only its own term contributes to the model. -/
theorem paperMajorModel_eq_arcTerm {X : ℝ} (hX : 4 ≤ X)
    {h a : ℕ} (hh : h ∈ paperMajorDenominators X)
    (ha : a ∈ paperMajorNumerators h) {x : AddCircle (1 : ℝ)}
    (hx : |paperArcCoordinate (x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)))| ≤
      paperArcRadius X h) :
    paperMajorModel X x = paperArcCoefficient h * paperContinuousTerm X
      (paperArcCoordinate (x - (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ)))) := by
  classical
  have hOther : ∀ h' ∈ paperMajorDenominators X,
      ∀ a' ∈ paperMajorNumerators h', (h', a') ≠ (h, a) → paperArcTerm X h' a' x = 0 := by
    intro h' hh' a' ha' hne
    unfold paperArcTerm
    dsimp only
    apply ite_eq_right
    intro hx'
    exact hne (paperMajorArcs_disjoint hX hh' hh ha' ha hx' hx)
  unfold paperMajorModel
  rw [Finset.sum_eq_single h]
  · rw [Finset.sum_eq_single a]
    · unfold paperArcTerm
      dsimp only
      rw [ite_eq_left hx]
    · intro a' ha' hne
      exact hOther h hh a' ha' (by intro he; exact hne (Prod.mk.inj he).2)
    · exact fun hnot => False.elim (hnot ha)
  · intro h' hh' hne
    apply Finset.sum_eq_zero
    intro a' ha'
    exact hOther h' hh' a' ha' (by intro he; exact hne (Prod.mk.inj he).1)
  · exact fun hnot => False.elim (hnot hh)

/-- Separation makes every positive moment a sum of local moments pointwise. -/
theorem paperMajorModel_norm_pow_eq_sum {X : ℝ} (hX : 4 ≤ X)
    (n : ℕ) (hn : 0 < n) (x : AddCircle (1 : ℝ)) :
    ‖paperMajorModel X x‖ ^ n =
      ∑ h ∈ paperMajorDenominators X, ∑ a ∈ paperMajorNumerators h,
        ‖paperArcTerm X h a x‖ ^ n := by
  classical
  by_cases hx : x ∈ paperMajorArcs X
  · obtain ⟨h, hh, a, ha, hxa⟩ := hx
    rw [paperMajorModel_eq_arcTerm hX hh ha hxa]
    symm
    have hOther : ∀ h' ∈ paperMajorDenominators X,
        ∀ a' ∈ paperMajorNumerators h', (h', a') ≠ (h, a) →
        ‖paperArcTerm X h' a' x‖ ^ n = 0 := by
      intro h' hh' a' ha' hne
      have hnot : ¬ |paperArcCoordinate (x - (((a' : ℝ) / h' : ℝ) :
          AddCircle (1 : ℝ)))| ≤ paperArcRadius X h' := by
        intro hx'
        exact hne (paperMajorArcs_disjoint hX hh' hh ha' ha hx' hxa)
      simp [paperArcTerm, hnot, ne_of_gt hn]
    rw [Finset.sum_eq_single h]
    · rw [Finset.sum_eq_single a]
      · simp [paperArcTerm, hxa]
      · intro a' ha' hne
        exact hOther h hh a' ha' (by intro he; exact hne (Prod.mk.inj he).2)
      · exact fun hnot => False.elim (hnot ha)
    · intro h' hh' hne
      apply Finset.sum_eq_zero
      intro a' ha'
      exact hOther h' hh' a' ha' (by intro he; exact hne (Prod.mk.inj he).1)
    · exact fun hnot => False.elim (hnot hh)
  · rw [paperMajorModel_eq_zero_of_not_mem hx, norm_zero, zero_pow (ne_of_gt hn)]
    symm
    apply Finset.sum_eq_zero
    intro h hh
    apply Finset.sum_eq_zero
    intro a ha
    have hnot : ¬ |paperArcCoordinate (x - (((a : ℝ) / h : ℝ) :
        AddCircle (1 : ℝ)))| ≤ paperArcRadius X h := by
      intro hxa
      exact hx ⟨h, hh, a, ha, hxa⟩
    simp [paperArcTerm, hnot, ne_of_gt hn]

#print axioms paperMajorArcs_disjoint
#print axioms paperMajorModel_eq_arcTerm
#print axioms paperMajorModel_norm_pow_eq_sum

end GoldbachAudit.PaperA
