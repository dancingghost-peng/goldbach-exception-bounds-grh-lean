import PaperATwistedDirichletPerron

/-! The actual arbitrary-phase zeta Perron formula, specialized from conductor one. -/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory ArithmeticFunction
open scoped LSeries.notation

namespace GoldbachAudit.PaperA

theorem paperTwistedWeight_zeta_perron (B : ℝ) {X : ℝ} (hX : 0 < X) :
    HasSum (fun n : ℕ => (Λ n : ℂ) * paperTwistedWeight B ((n : ℝ) / X))
      ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, twistedZetaVerticalIntegrand X B 2 t) := by
  have h := paperTwistedWeight_dirichlet_perron (1 : DirichletCharacter ℂ 1) B hX
  have hChi (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    have hn : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hn, map_one]
  simpa only [Pi.mul_apply, hChi, one_mul, DirichletCharacter.LFunction_modOne_eq,
    twistedZetaVerticalIntegrand, twistedZetaContourIntegrand, scaledTwistedMellin,
    Complex.ofReal_ofNat, mul_assoc] using h

theorem twistedZetaVerticalIntegrand_right_integrable (B : ℝ) {X : ℝ} (hX : 0 < X) :
    Integrable (twistedZetaVerticalIntegrand X B 2) := by
  have h := twistedDirichletVerticalIntegrand_right_integrable (1 : DirichletCharacter ℂ 1) B hX
  have hFunction : twistedDirichletVerticalIntegrand (1 : DirichletCharacter ℂ 1) X B 2 =
      twistedZetaVerticalIntegrand X B 2 := by
    funext t
    simp only [twistedDirichletVerticalIntegrand, twistedZetaVerticalIntegrand,
      twistedDirichletContourIntegrand, twistedZetaContourIntegrand,
      DirichletCharacter.LFunction_modOne_eq]
  rw [hFunction] at h
  exact h

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperTwistedWeight_zeta_perron
#print axioms GoldbachAudit.PaperA.paperTwistedWeight_zeta_perron
#check GoldbachAudit.PaperA.twistedZetaVerticalIntegrand_right_integrable
#print axioms GoldbachAudit.PaperA.twistedZetaVerticalIntegrand_right_integrable
