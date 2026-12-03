import PaperAZetaKernel

/-! Conductor-local GRH interfaces, with actual completion-zero transfer.
There is no implication from a bounded conductor range to global GRH. -/

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def ModulusGRH (q : ℕ) [NeZero q] : Prop :=
  ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 →
      s.re = 1 / 2

def PrimitiveDirichletGRHUpTo (B : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ B → ModulusGRH q

theorem ModulusGRH.of_global (grh : PaperADirichletFoundation.PrimitiveDirichletGRH)
    (q : ℕ) [NeZero q] : ModulusGRH q := grh q

theorem PrimitiveDirichletGRHUpTo.of_global
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH) (B : ℝ) :
    PrimitiveDirichletGRHUpTo B := fun q _ _ => grh q

theorem PrimitiveDirichletGRHUpTo.modulus {B : ℝ}
    (grh : PrimitiveDirichletGRHUpTo B) {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ B) :
    ModulusGRH q := grh q hq

theorem PrimitiveDirichletGRHUpTo.mono {B C : ℝ}
    (grh : PrimitiveDirichletGRHUpTo C) (hBC : B ≤ C) : PrimitiveDirichletGRHUpTo B :=
  fun q _ hq => grh q (hq.trans hBC)

theorem PrimitiveDirichletGRHUpTo.one {B : ℝ}
    (grh : PrimitiveDirichletGRHUpTo B) (hB : 1 ≤ B) : ModulusGRH 1 :=
  grh 1 (by simpa using hB)

theorem primitiveDirichletGRH_iff_all_conductor_bounds :
    PaperADirichletFoundation.PrimitiveDirichletGRH ↔ ∀ B : ℝ, PrimitiveDirichletGRHUpTo B := by
  constructor
  · exact PrimitiveDirichletGRHUpTo.of_global
  · intro h q _ χ hPrimitive s hs0 hs1 hz
    exact h (q : ℝ) q le_rfl χ hPrimitive s hs0 hs1 hz

end GoldbachAudit.PaperA

namespace PaperADirichletFoundation

open GoldbachAudit.PaperA

theorem paperCompletedL_zero_re_eq_half_local {q : ℕ} [NeZero q]
    (grh : ModulusGRH q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) {s : ℂ}
    (hz : paperCompletedL χ s = 0) : s.re = 1 / 2 := by
  obtain ⟨hs0, hs1⟩ := paperCompletedL_zero_in_strip hχ hPrimitive hz
  exact grh χ hPrimitive s hs0 hs1 ((paperCompletedL_zero_iff χ hs0).mp hz)

end PaperADirichletFoundation

namespace PaperAZetaFoundation

open GoldbachAudit.PaperA

theorem paperZetaCompletion_zero_re_eq_half_local (grh : ModulusGRH 1)
    {s : ℂ} (hz : paperZetaCompletion s = 0) : s.re = 1 / 2 := by
  obtain ⟨hs0, hs1⟩ := paperZetaCompletion_zero_in_strip hz
  have hZeta := (paperZetaCompletion_zero_iff hs0 hs1).mp hz
  apply grh (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one s hs0 hs1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using hZeta

end PaperAZetaFoundation
