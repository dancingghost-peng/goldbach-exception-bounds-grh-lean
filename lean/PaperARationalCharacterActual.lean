import PaperACharacterInduction
import PaperATwistedMellin
import PaperAArcFourier
import Mathlib.Data.ZMod.Units

/-! Exact bridges between the actual circle sum and the canonical character sums. -/

noncomputable section

open Finset ArithmeticFunction
open scoped BigOperators LSeries.notation

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperPhase_add (u v n : ℝ) :
    paperPhase (u + v) n = paperPhase u n * paperPhase v n := by
  unfold paperPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem paperPhase_comm (u v : ℝ) : paperPhase u v = paperPhase v u := by
  unfold paperPhase
  congr 1
  push_cast
  ring

theorem paperPhase_eq_twist {X : ℝ} (hX : 0 < X) (beta n : ℝ) :
    paperPhase beta n = paperTwist (beta * X) (n / X) := by
  unfold paperPhase paperTwist paperTwistFrequency
  congr 1
  push_cast
  field_simp [show (X : ℂ) ≠ 0 by exact_mod_cast hX.ne']

theorem paperFiniteCharacterSum_eq_tsum {X : ℝ} (hX : 0 < X) (beta : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    paperFiniteCharacterSum X beta χ =
      ∑' n : ℕ, (↗χ * ↗Λ) n * paperTwistedWeight (beta * X) ((n : ℝ) / X) := by
  have hFinite : paperFiniteCharacterSum X beta χ =
      ∑' n : ℕ, (mangoldtWeight X n : ℂ) * paperPhase beta n * χ n := by
    symm
    unfold paperFiniteCharacterSum
    apply tsum_eq_sum
    intro n hn
    have hfloor : ⌊3 * X⌋₊ < n := by
      simp only [mem_range] at hn
      omega
    have hn' : 3 * X < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hfloor
    simp only [mangoldtWeight_eq_zero_of_ge X hX n hn'.le, Complex.ofReal_zero,
      zero_mul]
  rw [hFinite]
  apply tsum_congr
  intro n
  rw [paperPhase_eq_twist hX]
  simp only [mangoldtWeight, Complex.ofReal_mul, paperTwistedWeight, Pi.mul_apply]
  ring

variable {h : ℕ} [NeZero h]

theorem paperIntGridPhase_eq_stdAddChar (a : ℤ) (n : ℕ) :
    paperPhase ((a : ℝ) / h) n = ZMod.stdAddChar ((a : ZMod h) * (n : ZMod h)) := by
  have hcast : (a : ZMod h) * (n : ZMod h) = ((a * (n : ℤ) : ℤ) : ZMod h) := by
    push_cast
    rfl
  rw [hcast, ZMod.stdAddChar_coe]
  unfold paperPhase
  congr 1
  push_cast
  ring

theorem paperFiniteRationalSum_eq_mangoldtSum_int (X beta : ℝ) (a : (ZMod h)ˣ)
    (A : ℤ) (ha : (a : ZMod h) = -(A : ZMod h)) :
    paperFiniteRationalSum X beta a =
      mangoldtSum X ((((A : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) := by
  unfold paperFiniteRationalSum mangoldtSum finitePrimeSum
  apply sum_congr rfl
  intro n hn
  rw [paperFourier_coe_eq_phase]
  simp only [Int.cast_natCast]
  rw [paperPhase_comm (n : ℝ) ((A : ℝ) / h + beta), paperPhase_add, ha]
  have hPhase : ZMod.stdAddChar (-(-(A : ZMod h) * (n : ZMod h))) =
      paperPhase ((A : ℝ) / h) n := by
    rw [paperIntGridPhase_eq_stdAddChar]
    congr 1
    ring
  rw [hPhase]
  ring

omit [NeZero h] in
theorem paperIntUnit_exists (A : ℤ) (hCop : A.natAbs.Coprime h) :
    ∃ a : (ZMod h)ˣ, (a : ZMod h) = -(A : ZMod h) := by
  have hInt : IsCoprime A (h : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr
    (by simpa only [Int.gcd_def, Int.natAbs_natCast] using hCop.gcd_eq_one)
  refine ⟨ZMod.unitOfIsCoprime (-A) hInt.neg_left, ?_⟩
  simp only [ZMod.coe_unitOfIsCoprime, Int.cast_neg]

theorem paperFiniteRationalSum_eq_mangoldtSum (X beta : ℝ) (a : (ZMod h)ˣ) :
    paperFiniteRationalSum X beta a =
      mangoldtSum X (((-((a : ZMod h).val : ℝ) / h + beta : ℝ)) : AddCircle (1 : ℝ)) := by
  unfold paperFiniteRationalSum mangoldtSum finitePrimeSum
  apply sum_congr rfl
  intro n hn
  rw [paperFourier_coe_eq_phase]
  simp only [Int.cast_natCast]
  rw [paperPhase_comm (n : ℝ) (-((a : ZMod h).val : ℝ) / h + beta), paperPhase_add]
  have hGrid := paperGridPhase_eq_stdAddChar (h := h) (a : ZMod h).val n
  rw [ZMod.natCast_zmod_val] at hGrid
  have hPhase : ZMod.stdAddChar (-((a : ZMod h) * (n : ZMod h))) =
      paperPhase (-((a : ZMod h).val : ℝ) / h) n := by
    rw [hGrid]
    congr 1
    ring
  rw [hPhase]
  ring

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperFiniteCharacterSum_eq_tsum
#print axioms GoldbachAudit.PaperA.paperFiniteRationalSum_eq_mangoldtSum
