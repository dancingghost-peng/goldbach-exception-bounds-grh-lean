import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import PaperARamanujanDivisors

/-!
Actual finite Dirichlet-character expansion on (Z/hZ)^times, its Parseval
identity and the l1 coefficient bound. The construction includes h = 1.
-/

noncomputable section

open Finset
open scoped BigOperators ComplexConjugate

set_option autoImplicit false

namespace GoldbachAudit.PaperA

variable {h : ℕ} [NeZero h]

def paperCharacterCoefficient (F : (ZMod h)ˣ → ℂ) (χ : DirichletCharacter ℂ h) : ℂ :=
  (Nat.totient h : ℂ)⁻¹ * ∑ u : (ZMod h)ˣ, F u * conj (χ u)

omit [NeZero h] in
theorem paperCharacter_conj_unit (χ : DirichletCharacter ℂ h) (u : (ZMod h)ˣ) :
    conj (χ u) = χ ((u : ZMod h)⁻¹) := by
  symm
  calc
    _ = ((χ.toUnitHom (u⁻¹) : ℂˣ) : ℂ) := by rw [ZMod.inv_coe_unit]; rfl
    _ = (χ u)⁻¹ := by simp only [map_inv, Units.val_inv_eq_inv_val, MulChar.coe_toUnitHom]
    _ = conj (χ u) := Complex.inv_eq_conj (χ.unit_norm_eq_one u)

theorem paperCharacter_unit_kernel (u v : (ZMod h)ˣ) :
    (∑ χ : DirichletCharacter ℂ h, conj (χ u) * χ v) =
      if u = v then (Nat.totient h : ℂ) else 0 := by
  simp_rw [paperCharacter_conj_unit]
  simpa only [Units.val_inj] using
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod h)

theorem paperCharacter_expansion (F : (ZMod h)ˣ → ℂ) (v : (ZMod h)ˣ) :
    (∑ χ : DirichletCharacter ℂ h, paperCharacterCoefficient F χ * χ v) = F v := by
  have hphi : (Nat.totient h : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos h)).ne'
  have hShuffle :
      (∑ χ : DirichletCharacter ℂ h, paperCharacterCoefficient F χ * χ v) =
      (Nat.totient h : ℂ)⁻¹ * ∑ u : (ZMod h)ˣ,
        F u * (∑ χ : DirichletCharacter ℂ h, conj (χ u) * χ v) := by
    simp only [paperCharacterCoefficient, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro χ hχ
    ring
  rw [hShuffle]
  simp_rw [paperCharacter_unit_kernel]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  field_simp

theorem paperCharacterCoefficient_conj (F : (ZMod h)ˣ → ℂ) (χ : DirichletCharacter ℂ h) :
    conj (paperCharacterCoefficient F χ) =
      (Nat.totient h : ℂ)⁻¹ * ∑ u : (ZMod h)ˣ, conj (F u) * χ u := by
  simp only [paperCharacterCoefficient, map_mul, map_inv₀, map_natCast, map_sum, Complex.conj_conj]

theorem paperCharacter_parseval_complex (F : (ZMod h)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ h,
      paperCharacterCoefficient F χ * conj (paperCharacterCoefficient F χ)) =
      (Nat.totient h : ℂ)⁻¹ * ∑ u : (ZMod h)ˣ, F u * conj (F u) := by
  calc
    _ = (Nat.totient h : ℂ)⁻¹ * ∑ u : (ZMod h)ˣ,
        conj (F u) * ∑ χ : DirichletCharacter ℂ h, paperCharacterCoefficient F χ * χ u := by
      simp only [paperCharacterCoefficient_conj, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro χ hχ
      ring
    _ = _ := by
      simp_rw [paperCharacter_expansion]
      congr 1
      apply sum_congr rfl
      intro u hu
      ring

theorem paperCharacterCoefficient_norm_square_sum (F : (ZMod h)ˣ → ℂ)
    (hF : ∀ u, ‖F u‖ = 1) :
    (∑ χ : DirichletCharacter ℂ h, ‖paperCharacterCoefficient F χ‖ ^ 2) = 1 := by
  have hphi : (Nat.totient h : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos h)).ne'
  have hSum :
      ((∑ χ : DirichletCharacter ℂ h, ‖paperCharacterCoefficient F χ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    change Complex.ofRealHom (∑ χ : DirichletCharacter ℂ h, ‖paperCharacterCoefficient F χ‖ ^ 2) = _
    rw [map_sum]
    calc
      _ = ∑ χ : DirichletCharacter ℂ h,
          paperCharacterCoefficient F χ * conj (paperCharacterCoefficient F χ) := by
        apply sum_congr rfl
        intro χ hχ
        change ((‖paperCharacterCoefficient F χ‖ ^ 2 : ℝ) : ℂ) = _
        rw [Complex.ofReal_pow]
        exact (Complex.mul_conj' _).symm
      _ = (Nat.totient h : ℂ)⁻¹ * ∑ u : (ZMod h)ˣ, F u * conj (F u) :=
        paperCharacter_parseval_complex F
      _ = 1 := by
        simp_rw [Complex.mul_conj', hF]
        simp only [one_pow, Complex.ofReal_one, sum_const, card_univ, nsmul_eq_mul, mul_one,
          ZMod.card_units_eq_totient]
        exact inv_mul_cancel₀ hphi
  exact_mod_cast hSum

theorem paperCharacterCoefficient_norm_sum_le (F : (ZMod h)ˣ → ℂ)
    (hF : ∀ u, ‖F u‖ = 1) :
    (∑ χ : DirichletCharacter ℂ h, ‖paperCharacterCoefficient F χ‖) ≤ Real.sqrt (Nat.totient h) := by
  have hCard : Fintype.card (DirichletCharacter ℂ h) = Nat.totient h := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ h
  have hCS := sum_mul_sq_le_sq_mul_sq univ
    (fun χ : DirichletCharacter ℂ h => ‖paperCharacterCoefficient F χ‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    paperCharacterCoefficient_norm_square_sum F hF, one_mul, hCard] at hCS
  exact (Real.le_sqrt (sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)).mpr hCS

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperCharacter_expansion
#print axioms GoldbachAudit.PaperA.paperCharacterCoefficient_norm_square_sum
#print axioms GoldbachAudit.PaperA.paperCharacterCoefficient_norm_sum_le
