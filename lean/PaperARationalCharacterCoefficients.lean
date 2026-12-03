import PaperADirichletFiniteExpansion

/-! The actual rational additive phase and all of its Dirichlet coefficients. -/

noncomputable section

open Finset
open scoped BigOperators ComplexConjugate

set_option autoImplicit false

namespace GoldbachAudit.PaperA

variable {h : ℕ} [NeZero h]

/-- The negative phase; replacing a by -a gives the manuscript's positive phase. -/
def paperRationalUnitPhase (a u : (ZMod h)ˣ) : ℂ :=
  ZMod.stdAddChar (-((a : ZMod h) * (u : ZMod h)))

def paperRationalCharacterCoefficient (a : (ZMod h)ˣ) (χ : DirichletCharacter ℂ h) : ℂ :=
  paperCharacterCoefficient (paperRationalUnitPhase a) χ

theorem paperRationalUnitPhase_norm (a u : (ZMod h)ˣ) : ‖paperRationalUnitPhase a u‖ = 1 := by
  rw [paperRationalUnitPhase, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem paperRationalUnitPhase_sum (a : (ZMod h)ˣ) :
    (∑ u : (ZMod h)ˣ, paperRationalUnitPhase a u) =
      ∑ u : (ZMod h)ˣ, paperRationalUnitPhase 1 u := by
  exact Fintype.sum_bijective (fun u => a * u) (Group.mulLeft_bijective a) _ _
    (fun u => by simp [paperRationalUnitPhase])

theorem paperRationalUnitPhase_sum_one :
    (∑ u : (ZMod h)ˣ, paperRationalUnitPhase 1 u) = paperRamanujanSum h 1 := by
  unfold paperRamanujanSum
  apply sum_bij (fun (u : (ZMod h)ˣ) _ => (u : ZMod h).val)
  · intro u hu
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro u hu v hv he
    exact Units.val_injective (ZMod.val_injective h he)
  · intro a ha
    have ha0 := mem_filter.mp ha
    refine ⟨ZMod.unitOfCoprime a ha0.2, mem_univ _, ?_⟩
    simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (mem_range.mp ha0.1)]
  · intro u hu
    have heq := paperGridPhase_eq_stdAddChar (h := h) 1 (u : ZMod h).val
    simpa [paperRationalUnitPhase] using heq.symm

/-- The actual principal coefficient is mu(h)/phi(h), including h = 1. -/
theorem paperRationalCharacterCoefficient_principal (a : (ZMod h)ˣ) :
    paperRationalCharacterCoefficient a (1 : DirichletCharacter ℂ h) = paperArcCoefficient h := by
  unfold paperRationalCharacterCoefficient paperCharacterCoefficient
  simp only [MulChar.one_apply_coe, map_one, mul_one]
  rw [paperRationalUnitPhase_sum, paperRationalUnitPhase_sum_one,
    paperRamanujan_divisor_gcd_formula (NeZero.pos h) 1]
  simp only [Nat.gcd_one_right, Nat.divisors_one, sum_singleton, Nat.div_one, Nat.cast_one, mul_one]
  unfold paperArcCoefficient
  push_cast
  ring

theorem paperRationalCharacter_expansion (a u : (ZMod h)ˣ) :
    paperRationalUnitPhase a u =
      ∑ χ : DirichletCharacter ℂ h, paperRationalCharacterCoefficient a χ * χ u :=
  (paperCharacter_expansion (paperRationalUnitPhase a) u).symm

theorem paperRationalCharacterCoefficient_square_sum (a : (ZMod h)ˣ) :
    (∑ χ : DirichletCharacter ℂ h, ‖paperRationalCharacterCoefficient a χ‖ ^ 2) = 1 :=
  paperCharacterCoefficient_norm_square_sum (paperRationalUnitPhase a) (paperRationalUnitPhase_norm a)

theorem paperRationalCharacterCoefficient_norm_sum (a : (ZMod h)ˣ) :
    (∑ χ : DirichletCharacter ℂ h, ‖paperRationalCharacterCoefficient a χ‖) ≤
      Real.sqrt (Nat.totient h) :=
  paperCharacterCoefficient_norm_sum_le (paperRationalUnitPhase a) (paperRationalUnitPhase_norm a)

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperRationalCharacterCoefficient_principal
#print axioms GoldbachAudit.PaperA.paperRationalCharacterCoefficient_square_sum
#print axioms GoldbachAudit.PaperA.paperRationalCharacterCoefficient_norm_sum
