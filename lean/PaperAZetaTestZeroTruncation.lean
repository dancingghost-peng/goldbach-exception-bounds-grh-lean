import PaperASquaredZeroSum
import PaperATwistedZeroBounds

/-! Exhaustion of the actual zeta zeros for a general absolutely summable kernel. -/

noncomputable section
open Complex Complex.Hadamard Filter
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem zetaTestHeightMultiplicitySum_tendsto (H : ℂ → ℂ)
    (hSum : Summable (fun p : PaperZetaZeroIndex => H (zetaZeroPoint p)))
    (grh : PrimitiveDirichletGRH) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => ∑ rho ∈ zetaHeightPoints grh (T n),
      (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho)
      atTop (𝓝 (∑' p : PaperZetaZeroIndex, H (zetaZeroPoint p))) := by
  have h := hSum.hasSum.comp (zetaHeightIndexFinset_tendsto_atTop grh hT)
  have hEq : (fun n => ∑ rho ∈ zetaHeightPoints grh (T n),
      (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho) =
      (fun n => ∑ p ∈ zetaHeightIndexFinset grh (T n), H (zetaZeroPoint p)) := by
    funext n
    exact zetaHeightMultiplicitySum_eq_indexSum grh (T n) H
  rw [hEq]
  exact h

theorem twistedZetaHeightMultiplicitySum_tendsto {X : ℝ} (hX : 0 < X)
    (grh : PrimitiveDirichletGRH) (B : ℝ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => ∑ rho ∈ zetaHeightPoints grh (T n),
      (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledTwistedMellin X B rho)
      atTop (𝓝 (∑' p : PaperZetaZeroIndex, scaledTwistedMellin X B (zetaZeroPoint p))) :=
  zetaTestHeightMultiplicitySum_tendsto (scaledTwistedMellin X B)
    (summable_norm_iff.mp (scaledTwistedMellin_zeta_zero_norm_bound hX grh B).1) grh hT

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.twistedZetaHeightMultiplicitySum_tendsto
#print axioms GoldbachAudit.PaperA.twistedZetaHeightMultiplicitySum_tendsto
