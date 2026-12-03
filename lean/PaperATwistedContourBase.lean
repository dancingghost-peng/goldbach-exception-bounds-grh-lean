import PaperATwistedMellinAnalytic
import PaperADirichletFiniteContour

/-! Shared actual kernels for the arbitrary-phase primitive explicit formulas. -/

noncomputable section
open Complex
set_option autoImplicit false

namespace GoldbachAudit.PaperA

def scaledTwistedMellin (X B : ℝ) (s : ℂ) : ℂ := (X : ℂ) ^ s * paperTwistedMellin B s

def twistedDirichletContourIntegrand {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X B : ℝ) (s : ℂ) : ℂ :=
  -logDeriv (DirichletCharacter.LFunction χ) s * scaledTwistedMellin X B s

def twistedZetaContourIntegrand (X B : ℝ) (s : ℂ) : ℂ :=
  -logDeriv riemannZeta s * scaledTwistedMellin X B s

def twistedDirichletVerticalIntegrand {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X B sigma t : ℝ) : ℂ :=
  twistedDirichletContourIntegrand χ X B ((sigma : ℂ) + (t : ℂ) * I)

def twistedZetaVerticalIntegrand (X B sigma t : ℝ) : ℂ :=
  twistedZetaContourIntegrand X B ((sigma : ℂ) + (t : ℂ) * I)

theorem scaledTwistedMellin_analyticAt {X : ℝ} (hX : 0 < X) (B : ℝ)
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ (scaledTwistedMellin X B) s := by
  have hBase : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hPower : Differentiable ℂ (fun z : ℂ => (X : ℂ) ^ z) :=
    differentiable_id.const_cpow (Or.inl hBase)
  exact (hPower.analyticAt s).mul (paperTwistedMellin_analyticAt B hs)

theorem norm_scaledTwistedMellin {X : ℝ} (hX : 0 < X) (B : ℝ) (s : ℂ) :
    ‖scaledTwistedMellin X B s‖ = X ^ s.re * ‖paperTwistedMellin B s‖ := by
  rw [scaledTwistedMellin, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.scaledTwistedMellin_analyticAt
#print axioms GoldbachAudit.PaperA.scaledTwistedMellin_analyticAt
