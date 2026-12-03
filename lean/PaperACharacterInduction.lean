import PaperARationalCharacterCoefficients
import PaperANonunitMass

/-!
The actual finite character decomposition, canonical primitive-character
replacement and the complete U_h (sqrt(phi(h)) + 1) induction cost.
-/

noncomputable section

open Finset
open scoped BigOperators ComplexConjugate

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperFiniteCharacterSum (X beta : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ range (⌊3 * X⌋₊ + 1), (mangoldtWeight X n : ℂ) * paperPhase beta n * χ n

variable {h : ℕ} [NeZero h]

omit [NeZero h] in
theorem paperPrimitiveCharacter_agrees (χ : DirichletCharacter ℂ h) {n : ℕ} (hn : n.Coprime h) :
    χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod h) := by
  have hInt : IsCoprime (n : ℤ) (h : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr
    (by simpa only [Int.gcd_natCast_natCast] using hn.gcd_eq_one)
  simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hInt

omit [NeZero h] in
theorem paperCharacter_nonunit_zero (χ : DirichletCharacter ℂ h) {n : ℕ} (hn : ¬ n.Coprime h) :
    χ (n : ZMod h) = 0 :=
  χ.map_nonunit (fun hu => hn ((ZMod.isUnit_iff_coprime n h).mp hu))

theorem paperPrimitiveCharacter_eq_one_iff (χ : DirichletCharacter ℂ h) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro hp
    have hc := χ.changeLevel_primitiveCharacter
    rw [hp, map_one] at hc
    exact hc.symm
  · intro hc
    subst χ
    exact DirichletCharacter.primitiveCharacter_one

/-- No induction estimate is assumed: the discrepancy is supported on prime bases dividing h. -/
theorem paperFiniteCharacterSum_primitive_cost {X : ℝ} (hX : 1 ≤ X) (beta : ℝ)
    (χ : DirichletCharacter ℂ h) :
    ‖paperFiniteCharacterSum X beta χ - paperFiniteCharacterSum X beta χ.primitiveCharacter‖ ≤
      paperNonunitCost X h := by
  have hDiff : paperFiniteCharacterSum X beta χ - paperFiniteCharacterSum X beta χ.primitiveCharacter =
      -(∑ n ∈ (range (⌊3 * X⌋₊ + 1)).filter (fun n => ¬ n.Coprime h),
        (mangoldtWeight X n : ℂ) * (paperPhase beta n * χ.primitiveCharacter n)) := by
    unfold paperFiniteCharacterSum
    rw [← sum_sub_distrib, ← sum_neg_distrib, sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hCop : n.Coprime h
    · rw [paperPrimitiveCharacter_agrees χ hCop]
      rw [ite_eq_right (not_not.mpr hCop)]
      simp only [sub_self]
    · rw [paperCharacter_nonunit_zero χ hCop]
      rw [ite_eq_left hCop]
      ring
  rw [hDiff, norm_neg]
  apply paperNonunitWeightedSum_norm_le hX (NeZero.pos h)
  intro n
  rw [norm_mul, paperPhase_norm, one_mul]
  exact χ.primitiveCharacter.norm_le_one _

def paperFiniteRationalSum (X beta : ℝ) (a : (ZMod h)ˣ) : ℂ :=
  ∑ n ∈ range (⌊3 * X⌋₊ + 1), (mangoldtWeight X n : ℂ) * paperPhase beta n *
    ZMod.stdAddChar (-((a : ZMod h) * (n : ZMod h)))

def paperFiniteRationalUnitSum (X beta : ℝ) (a : (ZMod h)ˣ) : ℂ :=
  ∑ n ∈ range (⌊3 * X⌋₊ + 1), if n.Coprime h then
    (mangoldtWeight X n : ℂ) * paperPhase beta n *
      ZMod.stdAddChar (-((a : ZMod h) * (n : ZMod h))) else 0

/-- Actual finite unit projection expanded in every Dirichlet character. -/
theorem paperFiniteRationalUnitSum_expansion (X beta : ℝ) (a : (ZMod h)ˣ) :
    paperFiniteRationalUnitSum X beta a =
      ∑ χ : DirichletCharacter ℂ h,
        paperRationalCharacterCoefficient a χ * paperFiniteCharacterSum X beta χ := by
  unfold paperFiniteRationalUnitSum paperFiniteCharacterSum
  symm
  calc
    _ = ∑ n ∈ range (⌊3 * X⌋₊ + 1), (mangoldtWeight X n : ℂ) * paperPhase beta n *
        (∑ χ : DirichletCharacter ℂ h, paperRationalCharacterCoefficient a χ * χ n) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro χ hχ
      ring
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      by_cases hCop : n.Coprime h
      · have hExp : ZMod.stdAddChar (-((a : ZMod h) * (n : ZMod h))) =
            ∑ χ : DirichletCharacter ℂ h, paperRationalCharacterCoefficient a χ * χ n := by
          simpa only [paperRationalUnitPhase, ZMod.coe_unitOfCoprime] using
            paperRationalCharacter_expansion a (ZMod.unitOfCoprime n hCop)
        rw [ite_eq_left hCop, ← hExp]
      · simp only [paperCharacter_nonunit_zero _ hCop, mul_zero, sum_const_zero, ite_eq_right hCop]

theorem paperFiniteRationalSum_nonunit_cost {X : ℝ} (hX : 1 ≤ X) (beta : ℝ) (a : (ZMod h)ˣ) :
    ‖paperFiniteRationalSum X beta a - paperFiniteRationalUnitSum X beta a‖ ≤ paperNonunitCost X h := by
  have hDiff : paperFiniteRationalSum X beta a - paperFiniteRationalUnitSum X beta a =
      ∑ n ∈ (range (⌊3 * X⌋₊ + 1)).filter (fun n => ¬ n.Coprime h),
        (mangoldtWeight X n : ℂ) *
          (paperPhase beta n * ZMod.stdAddChar (-((a : ZMod h) * (n : ZMod h)))) := by
    unfold paperFiniteRationalSum paperFiniteRationalUnitSum
    rw [← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hCop : n.Coprime h
    · rw [ite_eq_left hCop, ite_eq_right (not_not.mpr hCop)]
      ring
    · rw [ite_eq_right hCop, ite_eq_left hCop]
      ring
  rw [hDiff]
  apply paperNonunitWeightedSum_norm_le hX (NeZero.pos h)
  intro n
  rw [norm_mul, paperPhase_norm, one_mul, ZMod.stdAddChar_apply]
  exact (Circle.norm_coe _).le

theorem paperRationalCharacter_primitive_induction_cost {X : ℝ} (hX : 1 ≤ X)
    (beta : ℝ) (a : (ZMod h)ˣ) :
    ‖(∑ χ : DirichletCharacter ℂ h, paperRationalCharacterCoefficient a χ * paperFiniteCharacterSum X beta χ) -
      (∑ χ : DirichletCharacter ℂ h,
        paperRationalCharacterCoefficient a χ * paperFiniteCharacterSum X beta χ.primitiveCharacter)‖ ≤
      paperNonunitCost X h * Real.sqrt (Nat.totient h) := by
  calc
    _ = ‖∑ χ : DirichletCharacter ℂ h, paperRationalCharacterCoefficient a χ *
        (paperFiniteCharacterSum X beta χ - paperFiniteCharacterSum X beta χ.primitiveCharacter)‖ := by
      congr 1
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro χ hχ
      ring
    _ ≤ ∑ χ : DirichletCharacter ℂ h, ‖paperRationalCharacterCoefficient a χ *
        (paperFiniteCharacterSum X beta χ - paperFiniteCharacterSum X beta χ.primitiveCharacter)‖ := norm_sum_le _ _
    _ ≤ ∑ χ : DirichletCharacter ℂ h, ‖paperRationalCharacterCoefficient a χ‖ * paperNonunitCost X h := by
      apply sum_le_sum
      intro χ hχ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (paperFiniteCharacterSum_primitive_cost hX beta χ) (norm_nonneg _)
    _ = paperNonunitCost X h * ∑ χ : DirichletCharacter ℂ h, ‖paperRationalCharacterCoefficient a χ‖ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro χ hχ
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (paperRationalCharacterCoefficient_norm_sum a)
      (paperNonunitCost_nonneg hX h)

/-- The complete actual nonunit plus primitive-induction cost from the paper. -/
theorem paperRationalCharacter_total_induction_cost {X : ℝ} (hX : 1 ≤ X)
    (beta : ℝ) (a : (ZMod h)ˣ) :
    ‖paperFiniteRationalSum X beta a -
      ∑ χ : DirichletCharacter ℂ h,
        paperRationalCharacterCoefficient a χ * paperFiniteCharacterSum X beta χ.primitiveCharacter‖ ≤
      paperNonunitCost X h * (Real.sqrt (Nat.totient h) + 1) := by
  have hId : paperFiniteRationalSum X beta a -
      ∑ χ : DirichletCharacter ℂ h,
        paperRationalCharacterCoefficient a χ * paperFiniteCharacterSum X beta χ.primitiveCharacter =
      (paperFiniteRationalSum X beta a - paperFiniteRationalUnitSum X beta a) +
      (paperFiniteRationalUnitSum X beta a -
        ∑ χ : DirichletCharacter ℂ h,
          paperRationalCharacterCoefficient a χ * paperFiniteCharacterSum X beta χ.primitiveCharacter) := by ring
  rw [hId]
  apply (norm_add_le _ _).trans
  have hNonunit := paperFiniteRationalSum_nonunit_cost hX beta a
  have hInduction := paperRationalCharacter_primitive_induction_cost hX beta a
  rw [← paperFiniteRationalUnitSum_expansion] at hInduction
  nlinarith only [hNonunit, hInduction]

open Classical in
/-- Precisely the principal character supplies a primitive pole term. -/
theorem paperRationalCharacter_pole_sum (a : (ZMod h)ˣ) (I : ℂ) :
    (∑ χ : DirichletCharacter ℂ h,
      paperRationalCharacterCoefficient a χ * (if χ.primitiveCharacter = 1 then I else 0)) =
      paperArcCoefficient h * I := by
  classical
  simp_rw [paperPrimitiveCharacter_eq_one_iff]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [paperRationalCharacterCoefficient_principal]

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperFiniteRationalUnitSum_expansion
#print axioms GoldbachAudit.PaperA.paperRationalCharacter_total_induction_cost
#print axioms GoldbachAudit.PaperA.paperRationalCharacter_pole_sum
