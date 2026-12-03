import PaperAZetaCompletion
import PaperAZeroKernel
import PaperADigammaBound
import PaperADirichletEulerBound
import PaperADirichletLogDerivDifference
import PaperADirichletKernelBounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
The conductor-one branch of the Paper A zero kernel. The completion is the
actual entire function `2 * riemannXi`, with its continuation values at 0
and 1. Its zero location, centered logarithmic-derivative sum and kernel
identity use exactly the same primitive Dirichlet GRH hypothesis as the
nonprincipal branch. No unconditional RH input is used.
-/

noncomputable section

set_option autoImplicit false

open Complex Complex.Hadamard Set
open PaperADirichletFoundation
open scoped ComplexConjugate

namespace PaperAZetaFoundation

/-- The actual pole-removed zeta completion does not vanish on `re s ≥ 1`. -/
theorem paperZetaCompletion_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    paperZetaCompletion s ≠ 0 := by
  by_cases hs1 : s = 1
  · simp [hs1, paperZetaCompletion_one]
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
    linarith
  have hZeta := riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_def_of_ne_zero hs0] at hZeta
  have hCompleted : completedRiemannZeta s ≠ 0 := by
    intro h
    exact hZeta (by rw [h, zero_div])
  rw [paperZetaCompletion_eq_raw hs0 hs1]
  exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hCompleted

/-- The functional equation excludes the entire closed left half-plane. -/
theorem paperZetaCompletion_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    paperZetaCompletion s ≠ 0 := by
  intro h
  have hRight : 1 ≤ (1 - s).re := by simp only [sub_re, one_re]; linarith
  exact paperZetaCompletion_ne_zero_of_one_le_re hRight
    (by rw [paperZetaCompletion_one_sub, h])

/-- Every zero of the actual completion lies in the open critical strip. -/
theorem paperZetaCompletion_zero_in_strip {s : ℂ} (hz : paperZetaCompletion s = 0) :
    0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra h
    exact paperZetaCompletion_ne_zero_of_re_nonpos (le_of_not_gt h) hz
  · by_contra h
    exact paperZetaCompletion_ne_zero_of_one_le_re (le_of_not_gt h) hz

/-- In the open strip the completion-zero equation is exactly the zeta-zero equation. -/
theorem paperZetaCompletion_zero_iff {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    paperZetaCompletion s = 0 ↔ riemannZeta s = 0 := by
  have h0 : s ≠ 0 := by intro h; simp [h] at hs0
  have h1 : s ≠ 1 := by intro h; simp [h] at hs1
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  rw [paperZetaCompletion_eq_raw h0 h1, riemannZeta_def_of_ne_zero h0]
  simp only [mul_eq_zero, h0, sub_ne_zero.mpr h1, false_or, div_eq_zero_iff, hG, or_false]

/-- The conductor-one instance is derived from the paper's original GRH quantifiers. -/
theorem paperZetaCompletion_zero_re_eq_half (grh : PrimitiveDirichletGRH)
    {s : ℂ} (hz : paperZetaCompletion s = 0) : s.re = 1 / 2 := by
  obtain ⟨hs0, hs1⟩ := paperZetaCompletion_zero_in_strip hz
  have hZeta := (paperZetaCompletion_zero_iff hs0 hs1).mp hz
  apply grh 1 (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one s hs0 hs1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using hZeta

/-- Conjugation symmetry, including the two continued values. -/
theorem paperZetaCompletion_conj (s : ℂ) :
    paperZetaCompletion (conj s) = conj (paperZetaCompletion s) := by
  by_cases hs0 : s = 0
  · simp [hs0, paperZetaCompletion_zero]
  by_cases hs1 : s = 1
  · simp [hs1, paperZetaCompletion_one]
  have hcs0 : conj s ≠ 0 := by
    intro h
    apply hs0
    have h' := congrArg conj h
    simpa using h'
  have hcs1 : conj s ≠ 1 := by
    intro h
    apply hs1
    have h' := congrArg conj h
    simpa using h'
  rw [paperZetaCompletion_eq_raw hcs0 hcs1, paperZetaCompletion_eq_raw hs0 hs1,
    completedRiemannZeta_conj]
  simp only [map_mul, map_sub, map_one]

theorem paperZetaCompletion_reflection (s : ℂ) :
    paperZetaCompletion s = (1 : ℂ) * conj (paperZetaCompletion (1 - conj s)) := by
  rw [paperZetaCompletion_one_sub, paperZetaCompletion_conj, conj_conj, one_mul]

/-- The real logarithmic derivative vanishes at nonzero critical-line values. -/
theorem paperZetaCompletion_logDeriv_re_zero {s : ℂ} (hs : s.re = 1 / 2)
    (hNonzero : paperZetaCompletion s ≠ 0) :
    (logDeriv paperZetaCompletion s).re = 0 :=
  logDeriv_re_zero_of_reflection paperZetaCompletion_differentiable
    paperZetaCompletion_reflection hs hNonzero

theorem paperZetaCompletion_order_at_two : analyticOrderNatAt paperZetaCompletion 2 = 0 := by
  by_contra h
  exact paperZetaCompletion_ne_zero_of_one_le_re (by norm_num)
    (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)

/-- Hadamard factorization centered at the actual nonzero point 2. -/
theorem paperZetaCompletion_centered_factorization :
    ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧ ∀ z : ℂ,
      paperZetaCompletion z = Complex.exp (Polynomial.eval (z - 2) P) *
        divisorCanonicalProduct 1 (fun w : ℂ => paperZetaCompletion (w + 2)) univ (z - 2) := by
  obtain ⟨P, hDegree, hFactor⟩ := hadamard_factorization_of_order_centered
    (f := paperZetaCompletion) (ρ := 1) (by norm_num) 2
    paperZetaCompletion_nontrivial paperZetaCompletion_order_one
  refine ⟨P, by simpa using hDegree, ?_⟩
  intro z
  simpa [paperZetaCompletion_order_at_two] using hFactor z

set_option maxHeartbeats 1000000 in
/-- The actual centered zero expansion, with all order and convergence inputs proved. -/
theorem paperZetaCompletion_hasSum_logDeriv :
    ∃ B : ℂ, ∀ z : ℂ, paperZetaCompletion z ≠ 0 →
      HasSum (fun p : divisorZeroIndex₀ (fun w : ℂ => paperZetaCompletion (w + 2)) univ =>
        1 / (z - (divisorZeroIndex₀_val p + 2)) + 1 / divisorZeroIndex₀_val p)
        (logDeriv paperZetaCompletion z - B) := by
  let g : ℂ → ℂ := fun w => paperZetaCompletion (w + 2)
  have hgOrder : EntireOfOrderAtMost 1 g :=
    paperZetaCompletion_order_one.comp_add_const (by norm_num) 2
  have hgNot : ∃ w : ℂ, g w ≠ 0 := by
    refine ⟨0, ?_⟩
    simpa [g] using paperZetaCompletion_ne_zero_of_one_le_re (s := 2) (by norm_num)
  have hSum : Summable (fun p : divisorZeroIndex₀ g univ =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ 2) := by
    simpa using hgOrder.summable_norm_inv_pow_divisorZeroIndex₀ (by norm_num) hgNot
  obtain ⟨P, hDegree, hFactor⟩ := paperZetaCompletion_centered_factorization
  have hgFactor : ∀ w : ℂ, g w =
      Complex.exp (Polynomial.eval w P) * divisorCanonicalProduct 1 g univ w := by
    intro w
    simpa [g] using hFactor (w + 2)
  refine ⟨Polynomial.eval 0 P.derivative, ?_⟩
  intro z hz
  have hAvoid : ∀ p : divisorZeroIndex₀ g univ, z - 2 ≠ divisorZeroIndex₀_val p := by
    intro p hp
    have hzero : g (z - 2) = 0 := by
      rw [hp]
      exact indexedZero_eq_zero hgOrder.differentiable p
    exact hz (by simpa [g] using hzero)
  have hExpansion := logDeriv_factorization hgFactor hSum hAvoid
  have hDeriv : logDeriv g (z - 2) = logDeriv paperZetaCompletion z := by
    simp [g, logDeriv_apply, deriv_comp_add_const]
  have hConstant : Polynomial.eval (z - 2) P.derivative = Polynomial.eval 0 P.derivative := by
    rw [Polynomial.eq_X_add_C_of_degree_le_one hDegree]
    simp
  rw [hDeriv, hConstant] at hExpansion
  have hs := summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hSum hAvoid
  have hValue : (∑' p : divisorZeroIndex₀ g univ,
      (1 / (z - 2 - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p)) =
      logDeriv paperZetaCompletion z - Polynomial.eval 0 P.derivative := by
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hExpansion.symm)
  have hsum := hs.hasSum
  rw [hValue] at hsum
  convert hsum using 1
  funext p
  congr 2
  ring

/-- The positive zero kernel for conductor one, under the original GRH hypothesis. -/
theorem paperZetaCompletion_zeroKernel_hasSum (grh : PrimitiveDirichletGRH) (t : ℝ) :
    HasSum (fun p : divisorZeroIndex₀ (fun w : ℂ => paperZetaCompletion (w + 2)) univ =>
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - (divisorZeroIndex₀_val p).im) ^ 2))
      (logDeriv paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := by
  let g : ℂ → ℂ := fun w => paperZetaCompletion (w + 2)
  let rho : divisorZeroIndex₀ g univ → ℂ := fun p => divisorZeroIndex₀_val p + 2
  have hg : Differentiable ℂ g := paperZetaCompletion_differentiable.comp (by fun_prop)
  have hRho : ∀ p, (rho p).re = 1 / 2 := by
    intro p
    exact paperZetaCompletion_zero_re_eq_half grh (indexedZero_eq_zero hg p)
  obtain ⟨B, hB⟩ := paperZetaCompletion_hasSum_logDeriv
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, paperZetaCompletion z ≠ 0 →
      HasSum (fun p : divisorZeroIndex₀ g univ =>
        1 / (z - rho p) + 1 / (rho p - 2)) (logDeriv paperZetaCompletion z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, add_sub_cancel_right] using hB z hz
  have hCritical : ∀ u : ℝ,
      paperZetaCompletion ((1 / 2 : ℂ) + (u : ℂ) * I) ≠ 0 →
      (logDeriv paperZetaCompletion ((1 / 2 : ℂ) + (u : ℂ) * I)).re = 0 := by
    intro u hu
    exact paperZetaCompletion_logDeriv_re_zero (by simp) hu
  have hKernel := zeroKernel_hasSum_of_logDerivExpansion paperZetaCompletion_differentiable
    paperZetaCompletion_nontrivial rho hRho hExpansion hCritical t
    (paperZetaCompletion_ne_zero_of_one_le_re (by simp))
  simpa [rho] using hKernel

set_option maxHeartbeats 1500000 in
/-- The actual zeta completion's logarithmic derivative, including pole removal. -/
theorem paperZetaCompletion_logDeriv_eq {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) (hZeta : riemannZeta s ≠ 0) :
    logDeriv paperZetaCompletion s = 1 / s + 1 / (s - 1) -
      (Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2 + logDeriv riemannZeta s := by
  let P : ℂ → ℂ := fun w => (Real.pi : ℂ) ^ (-w / 2)
  let G : ℂ → ℂ := fun w => Gamma (w / 2)
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hArg : 0 < (s / 2).re := by simp; linarith
  have hGamma : G s ≠ 0 := Gamma_ne_zero_of_re_pos hArg
  have hNoPole : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
    intro n h
    have hr := congrArg Complex.re h
    simp at hr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have dLinear : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) s := by
    simpa using (hasDerivAt_id s).div_const 2
  have dNegLinear : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) s := by
    simpa using (hasDerivAt_id s).neg.div_const 2
  have dP : HasDerivAt P (P s * Complex.log Real.pi * (-1 / 2)) s :=
    dNegLinear.const_cpow (Or.inl hpi)
  have dG : DifferentiableAt ℂ G s :=
    (differentiableAt_Gamma _ hNoPole).comp s dLinear.differentiableAt
  have dZeta : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hP : P s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
  have hNear : paperZetaCompletion =ᶠ[nhds s] fun w =>
      w * ((w - 1) * (P w * (G w * riemannZeta w))) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs,
      isOpen_compl_singleton.mem_nhds hs1] with w hw hw1
    have hw0 : w ≠ 0 := by intro h; simp [h] at hw
    have hGw : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos hw
    have hCompleted : completedRiemannZeta w = riemannZeta w * Gammaℝ w :=
      ((eq_div_iff hGw).mp (riemannZeta_def_of_ne_zero hw0)).symm
    rw [paperZetaCompletion_eq_raw hw0 hw1, hCompleted, Gammaℝ_def]
    dsimp [P, G]
    ring
  have hLogP : logDeriv P s = -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_apply, dP.deriv, ← Complex.ofReal_log Real.pi_pos.le]
    field_simp
  have hLogG : logDeriv G s = digamma (s / 2) / 2 := by
    have h := logDeriv_comp (f := Gamma) (g := fun w : ℂ => w / 2) (x := s)
      (differentiableAt_Gamma _ hNoPole) dLinear.differentiableAt
    change logDeriv (Gamma ∘ fun w : ℂ => w / 2) s = _ at h
    change logDeriv (Gamma ∘ fun w : ℂ => w / 2) s = _
    rw [h, dLinear.deriv, ← digamma_def]
    simp [div_eq_mul_inv]
  have hLogId : logDeriv (fun w : ℂ => w) s = 1 / s := logDeriv_id s
  have hLogSub : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
    simp [logDeriv_apply]
  have hN1 : G s * riemannZeta s ≠ 0 := mul_ne_zero hGamma hZeta
  have hN2 : P s * (G s * riemannZeta s) ≠ 0 := mul_ne_zero hP hN1
  have hN3 : (s - 1) * (P s * (G s * riemannZeta s)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hs1) hN2
  have d1 := dG.mul dZeta
  have d2 := dP.differentiableAt.mul d1
  have d3 := (differentiableAt_id.sub_const (1 : ℂ)).mul d2
  have hProduct : logDeriv (fun w : ℂ =>
      w * ((w - 1) * (P w * (G w * riemannZeta w)))) s =
      logDeriv (fun w : ℂ => w) s + (logDeriv (fun w : ℂ => w - 1) s +
        (logDeriv P s + (logDeriv G s + logDeriv riemannZeta s))) := by
    rw [logDeriv_fun_mul (f := fun w : ℂ => w)
      (g := fun w : ℂ => (w - 1) * (P w * (G w * riemannZeta w)))
      s hs0 hN3 differentiableAt_id d3,
      logDeriv_fun_mul (f := fun w : ℂ => w - 1)
        (g := fun w : ℂ => P w * (G w * riemannZeta w))
        s (sub_ne_zero.mpr hs1) hN2 (differentiableAt_id.sub_const 1) d2,
      logDeriv_fun_mul (f := P) (g := fun w : ℂ => G w * riemannZeta w)
        s hP hN1 dP.differentiableAt d1,
      logDeriv_fun_mul (f := G) (g := riemannZeta) s hGamma hZeta dG dZeta]
  rw [(logDeriv_congr_nhds hNear).eq_of_nhds, hProduct, hLogId, hLogSub, hLogP, hLogG]
  ring

/-- A reciprocal is controlled by any positive lower bound for its real part's modulus. -/
theorem norm_reciprocal_le_of_abs_re {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hRe : r ≤ |z.re|) : ‖1 / z‖ ≤ 1 / r := by
  rw [norm_div, norm_one]
  exact one_div_le_one_div_of_le hr (hRe.trans (abs_re_le_norm z))

/-- The uniform Euler-series bound specializes to the actual zeta function. -/
theorem norm_riemannZeta_logDeriv_le_two {s : ℂ} (hs : s.re = 2) :
    ‖logDeriv riemannZeta s‖ ≤ 2 := by
  have h := norm_LFunction_logDeriv_le_two (1 : DirichletCharacter ℂ 1) hs
  simpa only [DirichletCharacter.LFunction_modOne_eq] using h

/-- The explicit positive-kernel budget at the Euler-series point. -/
theorem paperZetaCompletion_logDeriv_re_le_half_U (t : ℝ) :
    (logDeriv paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re ≤ paperUq 1 t / 2 := by
  let s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hZeta : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s])
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; norm_num [s] at this
  have hExpansion := paperZetaCompletion_logDeriv_eq (by simp [s]) hs1 hZeta
  have hReal := congrArg Complex.re hExpansion
  simp only [add_re, sub_re, div_ofNat_re, ofReal_re] at hReal
  have hEuler : (logDeriv riemannZeta s).re ≤ 2 :=
    (re_le_norm _).trans (norm_riemannZeta_logDeriv_le_two (by simp [s]))
  have hPsi : (digamma (s / 2)).re ≤ 2 + Real.log (4 + |t|) := by
    have h := PaperADigammaBound.digamma_parity_bound 0 (Or.inl rfl) t
    simpa [s] using h
  have hInv0 : ‖1 / s‖ ≤ 1 / 2 :=
    norm_reciprocal_le_of_abs_re (by norm_num) (by norm_num [s])
  have hInv1 : ‖1 / (s - 1)‖ ≤ 1 := by
    have h := norm_reciprocal_le_of_abs_re (z := s - 1) (r := 1)
      (by norm_num) (by norm_num [s])
    simpa using h
  have hRe0 := (re_le_norm (1 / s)).trans hInv0
  have hRe1 := (re_le_norm (1 / (s - 1))).trans hInv1
  have hPi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  change (logDeriv paperZetaCompletion s).re ≤ _
  simp only [paperUq, Nat.cast_one, one_mul]
  linarith

/-- The zero sum itself satisfies the original conductor-one budget. -/
theorem paperZetaCompletion_zeroKernel_le_half_U (grh : PrimitiveDirichletGRH) (t : ℝ) :
    (∑' p : divisorZeroIndex₀ (fun w : ℂ => paperZetaCompletion (w + 2)) univ,
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - (divisorZeroIndex₀_val p).im) ^ 2)) ≤
      (10 + Real.log (4 + |t|)) / 2 := by
  rw [(paperZetaCompletion_zeroKernel_hasSum grh t).tsum_eq]
  simpa only [paperUq, Nat.cast_one, one_mul] using
    paperZetaCompletion_logDeriv_re_le_half_U t

/-- The centered zero sums yield the same constant-seven difference for `2 xi`. -/
theorem paperZetaCompletion_logDeriv_difference_le_seven
    (grh : PrimitiveDirichletGRH) (t : ℝ) :
    ‖logDeriv paperZetaCompletion ((1 / 4 : ℂ) + (t : ℂ) * I) -
      logDeriv paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)‖ ≤
      7 * (logDeriv paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := by
  let g : ℂ → ℂ := fun w => paperZetaCompletion (w + 2)
  let rho : divisorZeroIndex₀ g univ → ℂ := fun p => divisorZeroIndex₀_val p + 2
  have hg : Differentiable ℂ g := paperZetaCompletion_differentiable.comp (by fun_prop)
  have hRho : ∀ p, (rho p).re = 1 / 2 := by
    intro p
    exact paperZetaCompletion_zero_re_eq_half grh (indexedZero_eq_zero hg p)
  obtain ⟨B, hB⟩ := paperZetaCompletion_hasSum_logDeriv
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, paperZetaCompletion z ≠ 0 →
      HasSum (fun p : divisorZeroIndex₀ g univ =>
        1 / (z - rho p) + 1 / (rho p - 2)) (logDeriv paperZetaCompletion z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, add_sub_cancel_right] using hB z hz
  have hLeft : paperZetaCompletion ((1 / 4 : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro hz
    have hRe := paperZetaCompletion_zero_re_eq_half grh hz
    norm_num at hRe
  have hRight : paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
    paperZetaCompletion_ne_zero_of_one_le_re (by simp)
  have hKernel : HasSum (fun p : divisorZeroIndex₀ g univ =>
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - (rho p).im) ^ 2))
      (logDeriv paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := by
    simpa [rho] using paperZetaCompletion_zeroKernel_hasSum grh t
  exact logDeriv_difference_le_seven_of_kernel rho hRho hExpansion t hLeft hRight hKernel

/-- The zeta branch of the quarter-line logarithmic-derivative estimate. -/
theorem norm_riemannZeta_logDeriv_quarter_le_five_U
    (grh : PrimitiveDirichletGRH) (t : ℝ) :
    ‖logDeriv riemannZeta ((1 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      5 * (10 + Real.log (4 + |t|)) := by
  let sLeft : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  let sRight : ℂ := (2 : ℂ) + (t : ℂ) * I
  let R : ℂ → ℂ := fun s => 1 / s + 1 / (s - 1)
  have hLeftRe : 0 < sLeft.re := by norm_num [sLeft]
  have hRightRe : 0 < sRight.re := by norm_num [sRight]
  have hLeftOne : sLeft ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num [sLeft] at this
  have hRightOne : sRight ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num [sRight] at this
  have hZetaLeft : riemannZeta sLeft ≠ 0 := by
    intro h
    have hZero := (paperZetaCompletion_zero_iff hLeftRe (by norm_num [sLeft])).mpr h
    have hRe := paperZetaCompletion_zero_re_eq_half grh hZero
    norm_num [sLeft] at hRe
  have hZetaRight : riemannZeta sRight ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by norm_num [sRight])
  have hLeftExpansion := paperZetaCompletion_logDeriv_eq hLeftRe hLeftOne hZetaLeft
  have hRightExpansion := paperZetaCompletion_logDeriv_eq hRightRe hRightOne hZetaRight
  have hCancel : logDeriv riemannZeta sLeft =
      (logDeriv paperZetaCompletion sLeft - logDeriv paperZetaCompletion sRight) +
        logDeriv riemannZeta sRight +
          (digamma (sRight / 2) - digamma (sLeft / 2)) / 2 + (R sRight - R sLeft) := by
    rw [hLeftExpansion, hRightExpansion]
    dsimp [R]
    ring
  have hCompletionDiff :
      ‖logDeriv paperZetaCompletion sLeft - logDeriv paperZetaCompletion sRight‖ ≤
        7 * (paperUq 1 t / 2) :=
    (paperZetaCompletion_logDeriv_difference_le_seven grh t).trans
      (mul_le_mul_of_nonneg_left (paperZetaCompletion_logDeriv_re_le_half_U t) (by norm_num))
  have hEuler : ‖logDeriv riemannZeta sRight‖ ≤ 2 :=
    norm_riemannZeta_logDeriv_le_two (by norm_num [sRight])
  have hPsi : ‖(digamma (sRight / 2) - digamma (sLeft / 2)) / 2‖ ≤ 4 := by
    have hz : 1 / 8 ≤ (sLeft / 2).re := by norm_num [sLeft]
    have h := PaperADigammaBound.norm_digamma_add_seven_eighths_sub_le hz
    have hArg : sLeft / 2 + (7 / 8 : ℂ) = sRight / 2 := by dsimp [sLeft, sRight]; ring
    rw [hArg] at h
    have hRe : (sLeft / 2).re = 1 / 8 := by norm_num [sLeft]
    rw [hRe] at h
    norm_num at h
    rw [norm_div]
    norm_num
    linarith
  have hInvL0 : ‖1 / sLeft‖ ≤ 4 := by
    have h := norm_reciprocal_le_of_abs_re (z := sLeft) (r := 1 / 4)
      (by norm_num) (by norm_num [sLeft])
    norm_num at h ⊢
    exact h
  have hInvL1 : ‖1 / (sLeft - 1)‖ ≤ 4 / 3 := by
    have h := norm_reciprocal_le_of_abs_re (z := sLeft - 1) (r := 3 / 4)
      (by norm_num) (by norm_num [sLeft])
    norm_num at h ⊢
    exact h
  have hInvR0 : ‖1 / sRight‖ ≤ 1 / 2 :=
    norm_reciprocal_le_of_abs_re (by norm_num) (by norm_num [sRight])
  have hInvR1 : ‖1 / (sRight - 1)‖ ≤ 1 := by
    have h := norm_reciprocal_le_of_abs_re (z := sRight - 1) (r := 1)
      (by norm_num) (by norm_num [sRight])
    simpa using h
  have hRational : ‖R sRight - R sLeft‖ ≤ 7 := by
    calc
      _ ≤ ‖R sRight‖ + ‖R sLeft‖ := norm_sub_le _ _
      _ ≤ (‖1 / sRight‖ + ‖1 / (sRight - 1)‖) +
          (‖1 / sLeft‖ + ‖1 / (sLeft - 1)‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ 7 := by linarith
  change ‖logDeriv riemannZeta sLeft‖ ≤ _
  rw [hCancel]
  calc
    _ ≤ ((‖logDeriv paperZetaCompletion sLeft - logDeriv paperZetaCompletion sRight‖ +
        ‖logDeriv riemannZeta sRight‖) +
        ‖(digamma (sRight / 2) - digamma (sLeft / 2)) / 2‖) + ‖R sRight - R sLeft‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ ((7 * (paperUq 1 t / 2) + 2) + 4) + 7 :=
      add_le_add (add_le_add (add_le_add hCompletionDiff hEuler) hPsi) hRational
    _ ≤ 5 * (10 + Real.log (4 + |t|)) := by
      have hU := paperUq_ge_ten 1 t
      simp only [paperUq, Nat.cast_one, one_mul] at hU ⊢
      linarith

end PaperAZetaFoundation

#print axioms PaperAZetaFoundation.paperZetaCompletion_ne_zero_of_one_le_re
#print axioms PaperAZetaFoundation.paperZetaCompletion_ne_zero_of_re_nonpos
#print axioms PaperAZetaFoundation.paperZetaCompletion_zero_in_strip
#print axioms PaperAZetaFoundation.paperZetaCompletion_zero_iff
#print axioms PaperAZetaFoundation.paperZetaCompletion_zero_re_eq_half
#print axioms PaperAZetaFoundation.paperZetaCompletion_conj
#print axioms PaperAZetaFoundation.paperZetaCompletion_reflection
#print axioms PaperAZetaFoundation.paperZetaCompletion_logDeriv_re_zero
#print axioms PaperAZetaFoundation.paperZetaCompletion_order_at_two
#print axioms PaperAZetaFoundation.paperZetaCompletion_centered_factorization
#print axioms PaperAZetaFoundation.paperZetaCompletion_hasSum_logDeriv
#print axioms PaperAZetaFoundation.paperZetaCompletion_zeroKernel_hasSum
#print axioms PaperAZetaFoundation.paperZetaCompletion_logDeriv_eq
#print axioms PaperAZetaFoundation.norm_reciprocal_le_of_abs_re
#print axioms PaperAZetaFoundation.norm_riemannZeta_logDeriv_le_two
#print axioms PaperAZetaFoundation.paperZetaCompletion_logDeriv_re_le_half_U
#print axioms PaperAZetaFoundation.paperZetaCompletion_zeroKernel_le_half_U
#print axioms PaperAZetaFoundation.paperZetaCompletion_logDeriv_difference_le_seven
#print axioms PaperAZetaFoundation.norm_riemannZeta_logDeriv_quarter_le_five_U
