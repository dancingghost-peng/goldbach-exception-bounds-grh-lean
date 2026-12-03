import PaperADirichletZeroLocation
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
The actual archimedean and conductor terms in the logarithmic derivative
of the nonprincipal completion. The product-rule argument follows the
Schoenfeld Xi/LogDeriv proof, with the conductor and character left general.
-/

noncomputable section

open Complex Filter
open scoped Topology

set_option autoImplicit false

namespace PaperADirichletFoundation

theorem paperCompletedL_logDeriv_eq {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (hL : DirichletCharacter.LFunction χ s ≠ 0) :
    logDeriv (paperCompletedL χ) s =
      ((Real.log (q : ℝ) - Real.log Real.pi : ℝ) : ℂ) / 2 +
        Complex.digamma ((s + completedParity χ) / 2) / 2 +
          logDeriv (DirichletCharacter.LFunction χ) s := by
  let k : ℂ := completedParity χ
  let Q : ℂ → ℂ := fun w => (q : ℂ) ^ ((w + k) / 2)
  let P : ℂ → ℂ := fun w => (Real.pi : ℂ) ^ (-(w + k) / 2)
  let G : ℂ → ℂ := fun w => Complex.Gamma ((w + k) / 2)
  let L : ℂ → ℂ := DirichletCharacter.LFunction χ
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hArg : 0 < ((s + k) / 2).re := by
    dsimp [k]
    simp only [Complex.div_ofNat_re, Complex.add_re]
    linarith [completedParity_re_nonneg χ]
  have hGamma : G s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hArg
  have hNoPole : ∀ n : ℕ, (s + k) / 2 ≠ -(n : ℂ) := by
    intro n h
    have hr := congrArg Complex.re h
    simp at hr
    have hArg' := hArg
    simp only [Complex.div_ofNat_re, Complex.add_re] at hArg'
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have dLinear : HasDerivAt (fun w : ℂ => (w + k) / 2) (1 / 2) s := by
    simpa using ((hasDerivAt_id s).add_const k).div_const 2
  have dNegLinear : HasDerivAt (fun w : ℂ => -(w + k) / 2) (-1 / 2) s := by
    simpa using (((hasDerivAt_id s).add_const k).neg).div_const 2
  have dQ : HasDerivAt Q (Q s * Complex.log q * (1 / 2)) s :=
    dLinear.const_cpow (Or.inl hq)
  have dP : HasDerivAt P (P s * Complex.log Real.pi * (-1 / 2)) s :=
    dNegLinear.const_cpow (Or.inl hpi)
  have dG : DifferentiableAt ℂ G s :=
    (Complex.differentiableAt_Gamma _ hNoPole).comp s dLinear.differentiableAt
  have dL : DifferentiableAt ℂ L s :=
    DirichletCharacter.differentiable_LFunction hχ s
  have hQ : Q s ≠ 0 := conductorFactor_ne_zero χ s
  have hP : P s ≠ 0 := by exact Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
  have hNear : paperCompletedL χ =ᶠ[nhds s] fun w => Q w * (P w * (G w * L w)) := by
    have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds hs] with w hw
    rw [paperCompletedL_eq_gamma χ hw, Complex.Gammaℝ_def]
    dsimp [Q, P, G, L, k]
    ring
  have hLogQ : logDeriv Q s = (Real.log (q : ℝ) : ℂ) / 2 := by
    rw [logDeriv_apply, dQ.deriv]
    have hLog : Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) := by
      simp
    rw [hLog]
    field_simp
  have hLogP : logDeriv P s = -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_apply, dP.deriv, ← Complex.ofReal_log Real.pi_pos.le]
    field_simp
  have hLogG : logDeriv G s = Complex.digamma ((s + k) / 2) / 2 := by
    have h := logDeriv_comp (f := Complex.Gamma) (g := fun w : ℂ => (w + k) / 2) (x := s)
      (Complex.differentiableAt_Gamma _ hNoPole)
      dLinear.differentiableAt
    change logDeriv (Complex.Gamma ∘ fun w : ℂ => (w + k) / 2) s = _ at h
    change logDeriv (Complex.Gamma ∘ fun w : ℂ => (w + k) / 2) s = _
    rw [h, dLinear.deriv, ← Complex.digamma_def]
    simp [G, Function.comp_def, div_eq_mul_inv]
  have hLogProduct :
      logDeriv (fun w : ℂ => Q w * (P w * (G w * L w))) s =
        logDeriv Q s + (logDeriv P s + (logDeriv G s + logDeriv L s)) := by
    rw [logDeriv_fun_mul (f := Q) (g := fun w : ℂ => P w * (G w * L w))
      s hQ (mul_ne_zero hP (mul_ne_zero hGamma hL))
      dQ.differentiableAt (dP.differentiableAt.mul (dG.mul dL)),
      logDeriv_fun_mul (f := P) (g := fun w : ℂ => G w * L w)
        s hP (mul_ne_zero hGamma hL) dP.differentiableAt (dG.mul dL),
      logDeriv_fun_mul (f := G) (g := L) s hGamma hL dG dL]
  rw [(logDeriv_congr_nhds hNear).eq_of_nhds, hLogProduct, hLogQ, hLogP, hLogG]
  simp only [Complex.ofReal_sub]
  dsimp [k, L]
  ring

end PaperADirichletFoundation

#check PaperADirichletFoundation.paperCompletedL_logDeriv_eq
#print axioms PaperADirichletFoundation.paperCompletedL_logDeriv_eq
