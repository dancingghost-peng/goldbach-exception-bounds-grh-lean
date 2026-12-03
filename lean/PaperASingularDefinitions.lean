import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Shared finite arithmetic definitions for the actual singular-series proof. -/

noncomputable section

open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperCoprimeMobiusPhiSum (N T : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 T).filter (fun k => k.Coprime N),
    (ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ) ^ 2

end GoldbachAudit.PaperA
