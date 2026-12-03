import DirichletCompletedAudit
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDeriv

/-!
Conjugation symmetry of the actual nonprincipal Dirichlet completion and
the imaginary logarithmic derivative on its critical line.

The analytic-continuation argument follows the pattern of
`Complex.riemannZeta_conj` in Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean.
That file records the analogous Dirichlet completion result as a TODO.
-/

set_option autoImplicit false

namespace PaperADirichletFoundation

open Complex Filter Set
open scoped Topology ComplexConjugate

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem inv_character_ne_one {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : χ⁻¹ ≠ 1 := by
  intro h
  apply hχ
  have hi := congrArg (fun ψ : DirichletCharacter ℂ q => ψ⁻¹) h
  simpa using hi

theorem entire_eq_of_eq_right_halfPlane {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hRight : ∀ z : ℂ, 1 < z.re → f z = g z) : f = g := by
  have hfAnalytic : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hgAnalytic : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hEq : EqOn f g Set.univ :=
    hfAnalytic.eqOn_of_preconnected_of_eventuallyEq hgAnalytic isPreconnected_univ
      (by simp : (2 : ℂ) ∈ Set.univ)
      (eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : 1 < (2 : ℂ).re))
        hRight)
  exact funext fun z => hEq (by simp)

theorem LFunction_inv_conj_of_one_lt_re (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ⁻¹ s =
      conj (DirichletCharacter.LFunction χ (conj s)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hs,
    DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hs), LSeries, LSeries,
    conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀]
    have hCoeff : χ⁻¹ n = conj (χ n) := by
      change χ⁻¹ (n : ZMod q) = star (χ (n : ZMod q))
      exact (χ.star_apply' _).symm
    have hPower : (n : ℂ) ^ s = conj ((n : ℂ) ^ conj s) := by
      simpa only [conj_natCast] using
        Complex.conj_cpow (n : ℂ) s (by rw [natCast_arg]; exact Real.pi_ne_zero.symm)
    rw [hCoeff, hPower]

/-- Conjugating the character and the argument preserves the actual L-function. -/
theorem LFunction_inv_conj (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction χ⁻¹ s =
      conj (DirichletCharacter.LFunction χ (conj s)) := by
  have hg : Differentiable ℂ (fun z : ℂ => conj (DirichletCharacter.LFunction χ (conj z))) := by
    intro z
    simpa only [Function.comp_def] using
      (differentiableAt_conj_conj_iff.mpr
        (DirichletCharacter.differentiable_LFunction hχ (conj z)))
  have hEq := entire_eq_of_eq_right_halfPlane
    (DirichletCharacter.differentiable_LFunction (inv_character_ne_one hχ)) hg
    (fun z hz => LFunction_inv_conj_of_one_lt_re χ hz)
  exact congrFun hEq s

omit [NeZero q] in
theorem completedParity_conj (χ : DirichletCharacter ℂ q) :
    conj (completedParity χ) = completedParity χ := by
  classical
  unfold completedParity
  split_ifs <;> simp

theorem conj_natCast_cpow (n : ℕ) (s : ℂ) :
    conj ((n : ℂ) ^ s) = (n : ℂ) ^ conj s := by
  simpa only [conj_natCast, conj_conj] using
    (Complex.conj_cpow (n : ℂ) (conj s)
      (by rw [natCast_arg]; exact Real.pi_ne_zero.symm)).symm

theorem paperCompletedL_inv_conj_of_re_pos (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    paperCompletedL χ⁻¹ s = conj (paperCompletedL χ (conj s)) := by
  rw [paperCompletedL_eq_gamma χ⁻¹ hs,
    paperCompletedL_eq_gamma χ (by simpa using hs), completedParity_inv,
    map_mul, map_mul, conj_natCast_cpow, ← Complex.Gammaℝ_conj]
  simp only [map_add, map_div₀, map_ofNat, completedParity_conj, conj_conj]
  rw [LFunction_inv_conj χ hχ s]

/-- Conjugation symmetry for the entire conductor-normalized completion. -/
theorem paperCompletedL_inv_conj (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    paperCompletedL χ⁻¹ s = conj (paperCompletedL χ (conj s)) := by
  have hg : Differentiable ℂ (fun z : ℂ => conj (paperCompletedL χ (conj z))) := by
    intro z
    simpa only [Function.comp_def] using
      (differentiableAt_conj_conj_iff.mpr
        (paperCompletedL_differentiable hχ (conj z)))
  have hEq := entire_eq_of_eq_right_halfPlane
    (paperCompletedL_differentiable (inv_character_ne_one hχ)) hg
    (fun z hz => paperCompletedL_inv_conj_of_re_pos χ hχ (by linarith))
  exact congrFun hEq s

/-- A reflection-symmetric entire function has imaginary logarithmic
derivative at every nonzero value on the critical line. -/
theorem logDeriv_re_zero_of_reflection {f : ℂ → ℂ} {ε s : ℂ}
    (hf : Differentiable ℂ f)
    (hReflection : ∀ z : ℂ, f z = ε * conj (f (1 - conj z)))
    (hs : s.re = 1 / 2) (hNonzero : f s ≠ 0) : (logDeriv f s).re = 0 := by
  have hFixed : 1 - conj s = s := by
    apply Complex.ext <;> simp only [sub_re, one_re, conj_re, sub_im, one_im, conj_im] <;> linarith
  have hValue : f s = ε * conj (f s) := by simpa only [hFixed] using hReflection s
  have hEpsilon : ε ≠ 0 := by
    intro h
    rw [h, zero_mul] at hValue
    exact hNonzero hValue
  have hInner : HasDerivAt (fun z : ℂ => f (1 - z))
      (-deriv f (1 - conj s)) (conj s) := by
    simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
      (hf (1 - conj s)).hasDerivAt.comp (conj s)
        ((hasDerivAt_const (conj s) (1 : ℂ)).sub (hasDerivAt_id (conj s)))
  have hRight : HasDerivAt (fun z : ℂ => ε * conj (f (1 - conj z)))
      (ε * conj (-deriv f (1 - conj s))) s := by
    simpa only [Function.comp_def, conj_conj] using hInner.conj_conj.const_mul ε
  have hDeriv : deriv f s = ε * (-conj (deriv f s)) := by
    have hEq := congrArg (fun g : ℂ → ℂ => deriv g s) (funext hReflection)
    exact hEq.trans (by simpa only [hFixed, map_neg] using hRight.deriv)
  have hQuotient : logDeriv f s = -conj (logDeriv f s) := by
    simp only [logDeriv_apply]
    calc
      _ = (ε * (-conj (deriv f s))) / (ε * conj (f s)) :=
        congrArg₂ (fun a b : ℂ => a / b) hDeriv hValue
      _ = -conj (deriv f s / f s) := by
        rw [mul_div_mul_left _ _ hEpsilon, neg_div, map_div₀]
  have hReal := congrArg Complex.re hQuotient
  simp only [neg_re, conj_re] at hReal
  linarith

theorem paperCompletedL_reflection {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (s : ℂ) :
    paperCompletedL χ s = DirichletCharacter.rootNumber χ *
      conj (paperCompletedL χ (1 - conj s)) := by
  have h := paperCompletedL_one_sub hPrimitive (1 - s)
  rw [paperCompletedL_inv_conj χ hχ] at h
  simpa only [sub_sub_cancel, map_sub, map_one] using h

/-- The actual nonprincipal primitive completion has zero real logarithmic
derivative on the critical line away from its zeros. -/
theorem paperCompletedL_logDeriv_re_zero {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) {s : ℂ}
    (hs : s.re = 1 / 2) (hNonzero : paperCompletedL χ s ≠ 0) :
    (logDeriv (paperCompletedL χ) s).re = 0 :=
  logDeriv_re_zero_of_reflection (paperCompletedL_differentiable hχ)
    (paperCompletedL_reflection hχ hPrimitive) hs hNonzero

end PaperADirichletFoundation

#check PaperADirichletFoundation.paperCompletedL_inv_conj
#print axioms PaperADirichletFoundation.paperCompletedL_inv_conj
#check PaperADirichletFoundation.logDeriv_re_zero_of_reflection
#print axioms PaperADirichletFoundation.logDeriv_re_zero_of_reflection
#check PaperADirichletFoundation.paperCompletedL_logDeriv_re_zero
#print axioms PaperADirichletFoundation.paperCompletedL_logDeriv_re_zero
