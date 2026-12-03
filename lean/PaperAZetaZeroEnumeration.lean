import PaperASquaredExplicitFormula
import PaperAZetaSampling

/-!
Completeness of the actual centered divisor-zero index. Every zero of
the genuine conductor-one completion occurs, with its full divisor multiplicity.
-/

noncomputable section

set_option autoImplicit false

open Complex Complex.Hadamard Set
open PaperADirichletFoundation GoldbachAudit.PaperA

namespace PaperAZetaFoundation

theorem paperZetaCompletion_index_eq_zero (p : PaperZetaZeroIndex) :
    paperZetaCompletion (divisorZeroIndex₀_val p + 2) = 0 := by
  have hg : Differentiable ℂ (fun w : ℂ => paperZetaCompletion (w + 2)) :=
    paperZetaCompletion_differentiable.comp (by fun_prop)
  exact indexedZero_eq_zero hg p

set_option maxHeartbeats 1000000 in
/-- The centered index enumerates every genuine zeta-completion zero. -/
theorem paperZetaCompletion_zero_has_index {rho : ℂ} (hZero : paperZetaCompletion rho = 0) :
    ∃ p : PaperZetaZeroIndex, divisorZeroIndex₀_val p + 2 = rho := by
  let g : ℂ → ℂ := fun w => paperZetaCompletion (w + 2)
  have hg : Differentiable ℂ g := paperZetaCompletion_differentiable.comp (by fun_prop)
  have hNot : ∃ w, g w ≠ 0 := by
    refine ⟨0, ?_⟩
    simpa [g] using paperZetaCompletion_ne_zero_of_one_le_re (s := 2) (by norm_num)
  have hZeroShift : g (rho - 2) = 0 := by simpa [g] using hZero
  have hShiftNe : rho - 2 ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    norm_num at hRe
    linarith [(paperZetaCompletion_zero_in_strip hZero).2]
  have hFinite := entire_analyticOrder_ne_top hg hNot (rho - 2)
  have hNatNe : analyticOrderNatAt g (rho - 2) ≠ 0 := by
    intro hNat
    have hOrderZero : analyticOrderAt g (rho - 2) = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hFinite, hNat]
      rfl
    exact ((hg.analyticAt _).analyticOrderAt_eq_zero.mp hOrderZero) hZeroShift
  have hCard := divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hg hShiftNe
  have hNonempty : (divisorZeroIndex₀_fiberFinset g (rho - 2)).Nonempty := by
    apply Finset.card_pos.mp
    rw [hCard]
    exact Nat.pos_of_ne_zero hNatNe
  obtain ⟨p, hp⟩ := hNonempty
  refine ⟨p, ?_⟩
  have hVal : divisorZeroIndex₀_val p = rho - 2 :=
    (mem_divisorZeroIndex₀_fiberFinset g (rho - 2) p).mp hp
  rw [hVal]
  ring

theorem paperZetaCompletion_zero_iff_has_index (rho : ℂ) :
    paperZetaCompletion rho = 0 ↔ ∃ p : PaperZetaZeroIndex, divisorZeroIndex₀_val p + 2 = rho := by
  constructor
  · exact paperZetaCompletion_zero_has_index
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact paperZetaCompletion_index_eq_zero p

end PaperAZetaFoundation

#check PaperAZetaFoundation.paperZetaCompletion_index_eq_zero
#print axioms PaperAZetaFoundation.paperZetaCompletion_index_eq_zero
#check PaperAZetaFoundation.paperZetaCompletion_zero_has_index
#print axioms PaperAZetaFoundation.paperZetaCompletion_zero_has_index
#check PaperAZetaFoundation.paperZetaCompletion_zero_iff_has_index
#print axioms PaperAZetaFoundation.paperZetaCompletion_zero_iff_has_index
