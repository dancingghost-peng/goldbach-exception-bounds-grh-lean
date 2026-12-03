import GoldbachAudit.CertificateA
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! Paper A, Theorem on real dyadic windows (`setup.tex`).
The statement of GRH matches the primitive-character endpoint in the
separate GRH project. The circle-method bounds on the real residual
remain explicit hypotheses for the same family of Fourier coefficients. -/

set_option autoImplicit false

namespace GoldbachAudit.PaperA

/-- All primitive conductors, all heights, and all zeros in the open
critical strip. The modulus-one L-function is ζ by
`DirichletCharacter.LFunction_modOne_eq`. -/
def PrimitiveDirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 →
      s.re = 1 / 2

/-- Bounds to be proved for the real residual of the square of the exponential
sum minus the square of the major-arc model at the given scale. -/
structure DyadicFourierBounds (X : ℝ) (residual : ℤ → ℝ) : Prop where
  amplitude : ∀ n : ℕ, X < (n : ℝ) → (n : ℝ) ≤ 2 * X → Even n →
    ¬ GoldbachAudit.Reduction.Represents n →
    (974913 / 1000000 : ℝ) * X ≤ -residual n
  summable : Summable fun n : ℤ => residual n ^ 2
  energy : ∑' n : ℤ, residual n ^ 2 ≤
    (16827751 / 3860 : ℝ) * (Real.sqrt X * Real.log X ^ 3) * X ^ 2

/-- The dyadic assertion at the manuscript's starting point. To discharge
`circleMethod`, supply the manuscript's Fourier coefficients as `residual`
and prove all three bounds from GRH at every real scale above the threshold. -/
theorem dyadicCountUnderGRH (residual : ℝ → ℤ → ℝ)
    (circleMethod : PrimitiveDirichletGRH → ∀ X : ℝ, 2 * 10 ^ 18 ≤ X →
      DyadicFourierBounds X (residual X))
    (grh : PrimitiveDirichletGRH) (X : ℝ) (hX : 2 * 10 ^ 18 ≤ X) :
    ((dyadicExceptions X).card : ℤ) ≤
      ⌊(841387550000000000 / 183437884010817 : ℝ) *
        (Real.sqrt X * Real.log X ^ 3)⌋ := by
  have bounds := circleMethod grh X hX
  exact dyadicCountFromFourierBounds (by linarith : 0 < X) (residual X)
    bounds.amplitude bounds.summable bounds.energy

end GoldbachAudit.PaperA
