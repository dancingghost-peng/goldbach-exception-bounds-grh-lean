import PaperAZetaKernel
import PaperAFTCSampling

/-!
The conductor-one local zero count and sampling bridge.  The genuine entire
zeta completion supplies the zero kernel.  Only the transform-specific C1
property and weighted integrability are retained in the sampling theorem.
-/

noncomputable section

open Complex Complex.Hadamard MeasureTheory
open PaperADirichletFoundation

set_option autoImplicit false

namespace PaperAZetaFoundation

abbrev PaperZetaZeroIndex :=
  divisorZeroIndex₀ (fun w : ℂ => paperZetaCompletion (w + 2)) Set.univ

def paperZetaZeroWindow (t : ℝ) : Set PaperZetaZeroIndex :=
  {p | |t - (divisorZeroIndex₀_val p).im| ≤ 1}

theorem paperZetaZeroWindow_finset_card_le (grh : PrimitiveDirichletGRH) (t : ℝ)
    (s : Finset PaperZetaZeroIndex) (hs : ∀ p ∈ s, p ∈ paperZetaZeroWindow t) :
    (s.card : ℝ) ≤ (13 / 12 : ℝ) * paperUq 1 t := by
  have hLower : (s.card : ℝ) * (6 / 13 : ℝ) ≤
      (logDeriv paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := by
    calc
      _ = ∑ p ∈ s, (6 / 13 : ℝ) := by simp
      _ ≤ ∑ p ∈ s, (3 / 2 : ℝ) /
          ((3 / 2 : ℝ) ^ 2 + (t - (divisorZeroIndex₀_val p).im) ^ 2) :=
        Finset.sum_le_sum (fun p hp => zeroKernel_lower_of_abs_le_one (hs p hp))
      _ ≤ _ := sum_le_hasSum s (fun p _ => by positivity)
        (paperZetaCompletion_zeroKernel_hasSum grh t)
  have hUpper := paperZetaCompletion_logDeriv_re_le_half_U t
  nlinarith

theorem paperZetaZeroWindow_finite (grh : PrimitiveDirichletGRH) (t : ℝ) :
    (paperZetaZeroWindow t).Finite := by
  have hKernel := (paperZetaCompletion_zeroKernel_hasSum grh t).summable
  have hWindow := hKernel.subtype (paperZetaZeroWindow t)
  have hConstant : Summable (fun _ : paperZetaZeroWindow t => (6 / 13 : ℝ)) :=
    hWindow.of_nonneg_of_le (fun _ => by norm_num)
      (fun p => zeroKernel_lower_of_abs_le_one p.2)
  let : Finite (paperZetaZeroWindow t) :=
    Finite.of_summable_const (by norm_num : (0 : ℝ) < 6 / 13) hConstant
  exact Set.toFinite _

theorem paperZetaZeroWindow_ncard_le (grh : PrimitiveDirichletGRH) (t : ℝ) :
    ((paperZetaZeroWindow t).ncard : ℝ) ≤ (13 / 12 : ℝ) * paperUq 1 t := by
  have hFinite := paperZetaZeroWindow_finite grh t
  rw [Set.ncard_eq_toFinset_card _ hFinite]
  exact paperZetaZeroWindow_finset_card_le grh t hFinite.toFinset
    (fun p hp => hFinite.mem_toFinset.mp hp)

theorem paperZetaZeroSampling_le (grh : PrimitiveDirichletGRH)
    {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hWeighted : Integrable (fun t => paperUq 1 t * (‖F t‖ + ‖deriv F t‖))) :
    Summable (fun p : PaperZetaZeroIndex => ‖F (divisorZeroIndex₀_val p).im‖) ∧
      (∑' p : PaperZetaZeroIndex, ‖F (divisorZeroIndex₀_val p).im‖) ≤
      (13 / 24 : ℝ) * ∫ t : ℝ, paperUq 1 t * (‖F t‖ + ‖deriv F t‖) := by
  have h := PaperAFTCSampling.sampled_norm_sum_le_of_overlap
    (fun p : PaperZetaZeroIndex => (divisorZeroIndex₀_val p).im)
    (fun t => (13 / 12 : ℝ) * paperUq 1 t) hF
    (fun t s hs => paperZetaZeroWindow_finset_card_le grh t s hs)
    (by simpa only [mul_assoc] using hWeighted.const_mul (13 / 12 : ℝ))
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp only [mul_assoc, integral_const_mul]
  ring

end PaperAZetaFoundation

#check PaperAZetaFoundation.paperZetaZeroWindow_finset_card_le
#print axioms PaperAZetaFoundation.paperZetaZeroWindow_finset_card_le
#check PaperAZetaFoundation.paperZetaZeroWindow_finite
#print axioms PaperAZetaFoundation.paperZetaZeroWindow_finite
#check PaperAZetaFoundation.paperZetaZeroWindow_ncard_le
#print axioms PaperAZetaFoundation.paperZetaZeroWindow_ncard_le
#check PaperAZetaFoundation.paperZetaZeroSampling_le
#print axioms PaperAZetaFoundation.paperZetaZeroSampling_le
