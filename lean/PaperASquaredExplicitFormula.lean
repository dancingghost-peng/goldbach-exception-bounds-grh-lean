import PaperASquaredMellin
import PaperALogIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv

/-!
Analytic ingredients for the actual squared-weight explicit formula.
The Mellin weight, the entire completion and zero multiplicities are the
genuine functions already verified in the preceding modules. No explicit
formula is introduced as a hypothesis.
-/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology

namespace GoldbachAudit.PaperA

def squaredMellinClosedForm (s : ℂ) : ℂ :=
  16 * (1 / 4 : ℂ) ^ (s + 2) / (s + 2) +
    ((2 : ℂ) ^ s - (1 / 4 : ℂ) ^ s) / s +
      (9 * ((3 : ℂ) ^ s - (2 : ℂ) ^ s) / s -
        6 * ((3 : ℂ) ^ (s + 1) - (2 : ℂ) ^ (s + 1)) / (s + 1) +
          ((3 : ℂ) ^ (s + 2) - (2 : ℂ) ^ (s + 2)) / (s + 2))

theorem paperSquaredMellin_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ paperSquaredMellin s := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have hr := congrArg Complex.re h; simp at hr; linarith
  have hs2 : s + 2 ≠ 0 := by
    intro h; have hr := congrArg Complex.re h; simp at hr; linarith
  have hClosed : DifferentiableAt ℂ squaredMellinClosedForm s := by
    unfold squaredMellinClosedForm
    fun_prop (disch := first | assumption | norm_num)
  have hNear : paperSquaredMellin =ᶠ[𝓝 s] squaredMellinClosedForm := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact paperSquaredMellin_eq_pieces hz
  exact hClosed.congr_of_eventuallyEq hNear

theorem paperSquaredMellin_analyticAt {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ paperSquaredMellin s := by
  have hDiff : DifferentiableOn ℂ paperSquaredMellin {z : ℂ | 0 < z.re} :=
    fun z hz => (paperSquaredMellin_differentiableAt hz).differentiableWithinAt
  exact hDiff.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hs)

def scaledSquaredMellin (X : ℝ) (s : ℂ) : ℂ := (X : ℂ) ^ s * paperSquaredMellin s

theorem scaledSquaredMellin_analyticAt {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (scaledSquaredMellin X) s := by
  have hPower : Differentiable ℂ (fun z : ℂ => (X : ℂ) ^ z) :=
    differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))
  exact (hPower.analyticAt s).mul (paperSquaredMellin_analyticAt hs)

/-- A nonzero entire function has finite analytic order at every point. -/
theorem entire_analyticOrder_ne_top {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hNot : ∃ z, f z ≠ 0) (rho : ℂ) : analyticOrderAt f rho ≠ ⊤ := by
  intro h
  have hfZero := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero rho hf.analyticAt).mp h
  obtain ⟨z, hz⟩ := hNot
  exact hz (by rw [hfZero]; rfl)

set_option maxHeartbeats 1000000 in
/-- The multiplicity is the exact logarithmic-residue coefficient; the rest is analytic. -/
theorem entire_logDeriv_principal_part {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hNot : ∃ z, f z ≠ 0) (rho : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g rho ∧
      ∀ᶠ z in 𝓝[≠] rho,
        logDeriv f z = (analyticOrderNatAt f rho : ℂ) / (z - rho) + g z := by
  have hFinite := entire_analyticOrder_ne_top hf hNot rho
  obtain ⟨h, hh, hh0, hFac⟩ := (hf.analyticAt rho).analyticOrderAt_ne_top.mp hFinite
  have hFac' : f =ᶠ[𝓝 rho] fun z => (z - rho) ^ analyticOrderNatAt f rho * h z := by
    simpa only [smul_eq_mul] using hFac
  refine ⟨logDeriv h, ?_, ?_⟩
  · exact hh.deriv.div hh hh0
  · have hLogEq := logDeriv_congr_nhds hFac'
    have hNonzero : ∀ᶠ z in 𝓝 rho, h z ≠ 0 := hh.continuousAt.eventually_ne hh0
    have hAnalytic : ∀ᶠ z in 𝓝 rho, AnalyticAt ℂ h z := hh.eventually_analyticAt
    filter_upwards [hLogEq.filter_mono nhdsWithin_le_nhds,
      hNonzero.filter_mono nhdsWithin_le_nhds,
      hAnalytic.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hhz hAz hzr
    have hzrho : z ≠ rho := hzr
    rw [hz]
    rw [logDeriv_fun_mul (f := fun w : ℂ => (w - rho) ^ analyticOrderNatAt f rho) (g := h)
      z (pow_ne_zero _ (sub_ne_zero.mpr hzrho)) hhz
      ((differentiableAt_id.sub_const rho).pow _) hAz.differentiableAt]
    have hSub : logDeriv (fun w : ℂ => w - rho) z = 1 / (z - rho) := by
      simp [logDeriv_apply]
    have hPow : logDeriv (fun w : ℂ => (w - rho) ^ analyticOrderNatAt f rho) z =
        (analyticOrderNatAt f rho : ℂ) * logDeriv (fun w : ℂ => w - rho) z :=
      logDeriv_fun_pow (f := fun w : ℂ => w - rho) (by fun_prop) _
    rw [hPow, hSub]
    ring

/-- The analytic divided difference used to remove a weighted simple pole. -/
theorem analyticAt_dslope {H : ℂ → ℂ} {rho : ℂ} (hH : AnalyticAt ℂ H rho) :
    AnalyticAt ℂ (dslope H rho) rho := by
  obtain ⟨p, hp⟩ := hH
  exact hp.has_fpower_series_dslope_fslope.analyticAt

set_option maxHeartbeats 1000000 in
/-- Multiplying by an analytic test function gives residue `m * H(rho)`. -/
theorem weighted_entire_logDeriv_principal_part {f H : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hNot : ∃ z, f z ≠ 0) (rho : ℂ)
    (hH : AnalyticAt ℂ H rho) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g rho ∧
      ∀ᶠ z in 𝓝[≠] rho,
        -(logDeriv f z) * H z =
          -((analyticOrderNatAt f rho : ℂ) * H rho) / (z - rho) + g z := by
  obtain ⟨h, hh, hPrincipal⟩ := entire_logDeriv_principal_part hf hNot rho
  let m : ℂ := analyticOrderNatAt f rho
  refine ⟨fun z => -(m * dslope H rho z + h z * H z), ?_, ?_⟩
  · have hDs : AnalyticAt ℂ (fun z => m * dslope H rho z) rho :=
      analyticAt_const.mul (analyticAt_dslope hH)
    exact (hDs.add (hh.mul hH)).neg
  · filter_upwards [hPrincipal, self_mem_nhdsWithin] with z hz hzr
    have hzrho : z ≠ rho := hzr
    rw [hz, dslope_of_ne H hzrho]
    simp only [slope, smul_eq_mul]
    dsimp [m]
    field_simp [sub_ne_zero.mpr hzrho]
    ring

/-- Actual multiplicity-bearing principal part at every zero of the genuine zeta completion. -/
theorem squaredMellin_completedZeta_principal_part {X : ℝ} (hX : 0 < X)
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH)
    {rho : ℂ} (hZero : PaperAZetaFoundation.paperZetaCompletion rho = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g rho ∧
      ∀ᶠ z in 𝓝[≠] rho,
        -(logDeriv PaperAZetaFoundation.paperZetaCompletion z) * scaledSquaredMellin X z =
          -((analyticOrderNatAt PaperAZetaFoundation.paperZetaCompletion rho : ℂ) *
            scaledSquaredMellin X rho) / (z - rho) + g z := by
  have hRe := PaperAZetaFoundation.paperZetaCompletion_zero_re_eq_half grh hZero
  exact weighted_entire_logDeriv_principal_part
    PaperAZetaFoundation.paperZetaCompletion_differentiable
    PaperAZetaFoundation.paperZetaCompletion_nontrivial rho
    (scaledSquaredMellin_analyticAt hX (by linarith))

/-- The pole-removed zeta function is an actual nonzero entire function. -/
theorem zetaTimesSMinusOne_nontrivial : ∃ z, zetaTimesSMinusOne_entire z ≠ 0 := by
  refine ⟨1, ?_⟩
  simp only [zetaTimesSMinusOne_entire_one]
  norm_num

theorem entire_eventually_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hNot : ∃ z, f z ≠ 0) (rho : ℂ) : ∀ᶠ z in 𝓝[≠] rho, f z ≠ 0 := by
  rcases (hf.analyticAt rho).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact False.elim ((entire_analyticOrder_ne_top hf hNot rho) (analyticOrderAt_eq_top.mpr h))
  · exact h

/-- The ordinary zeta logarithmic derivative is the entire one minus its pole factor. -/
theorem zetaTimesSMinusOne_logDeriv_eq {s : ℂ} (hs1 : s ≠ 1) (hZeta : riemannZeta s ≠ 0) :
    logDeriv zetaTimesSMinusOne_entire s = 1 / (s - 1) + logDeriv riemannZeta s := by
  have hNear : zetaTimesSMinusOne_entire =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
    exact zetaTimesSMinusOne_entire_eq_mul_riemannZeta hw
  rw [(logDeriv_congr_nhds hNear).eq_of_nhds,
    logDeriv_fun_mul (f := fun w : ℂ => w - 1) (g := riemannZeta)
      s (sub_ne_zero.mpr hs1) hZeta (differentiableAt_id.sub_const 1)
      (differentiableAt_riemannZeta hs1)]
  simp [logDeriv_apply]

/-- Gamma-R is analytic at every point of the open right half-plane. -/
theorem GammaR_analyticAt_of_re_pos {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h := (differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero hG)
  exact h.congr (Filter.Eventually.of_forall fun z => by simp only [Pi.inv_apply, inv_inv])

set_option maxHeartbeats 1000000 in
/-- The paper completion and pole-removed zeta have exactly the same zero multiplicity in the strip. -/
theorem zetaTimesSMinusOne_order_eq_completion {rho : ℂ} (h0 : 0 < rho.re) (h1 : rho.re < 1) :
    analyticOrderNatAt zetaTimesSMinusOne_entire rho =
      analyticOrderNatAt PaperAZetaFoundation.paperZetaCompletion rho := by
  let K : ℂ → ℂ := fun s => s * Gammaℝ s
  have hRho0 : rho ≠ 0 := by intro h; simp [h] at h0
  have hRho1 : rho ≠ 1 := by intro h; simp [h] at h1
  have hK : AnalyticAt ℂ K rho := analyticAt_id.mul (GammaR_analyticAt_of_re_pos h0)
  have hKne : K rho ≠ 0 := mul_ne_zero hRho0 (Gammaℝ_ne_zero_of_re_pos h0)
  have hNear : PaperAZetaFoundation.paperZetaCompletion =ᶠ[𝓝 rho]
      fun s => K s * zetaTimesSMinusOne_entire s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h0,
      isOpen_compl_singleton.mem_nhds hRho1] with s hs hs1
    have hs0 : s ≠ 0 := by intro h; simp [h] at hs
    have hGamma : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
    have hCompleted : completedRiemannZeta s = riemannZeta s * Gammaℝ s :=
      ((eq_div_iff hGamma).mp (riemannZeta_def_of_ne_zero hs0)).symm
    rw [PaperAZetaFoundation.paperZetaCompletion_eq_raw hs0 hs1, hCompleted,
      zetaTimesSMinusOne_entire_eq_mul_riemannZeta hs1]
    dsimp [K]
    ring
  have hOrder := analyticOrderAt_congr hNear
  change analyticOrderAt PaperAZetaFoundation.paperZetaCompletion rho =
    analyticOrderAt (K * zetaTimesSMinusOne_entire) rho at hOrder
  rw [analyticOrderAt_mul hK (zetaTimesSMinusOne_entire_differentiable.analyticAt rho),
    hK.analyticOrderAt_eq_zero.mpr hKne, zero_add] at hOrder
  unfold analyticOrderNatAt
  rw [hOrder]

set_option maxHeartbeats 1000000 in
/-- The actual `-zeta'/zeta * X^s F(s)` has the correct negative zero residue, including multiplicity. -/
theorem squaredMellin_zeta_zero_principal_part {X : ℝ} (hX : 0 < X)
    {rho : ℂ} (hZero : PaperAZetaFoundation.paperZetaCompletion rho = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g rho ∧
      ∀ᶠ z in 𝓝[≠] rho,
        -(logDeriv riemannZeta z) * scaledSquaredMellin X z =
          -((analyticOrderNatAt PaperAZetaFoundation.paperZetaCompletion rho : ℂ) *
            scaledSquaredMellin X rho) / (z - rho) + g z := by
  obtain ⟨h0, h1⟩ := PaperAZetaFoundation.paperZetaCompletion_zero_in_strip hZero
  have hRho1 : rho ≠ 1 := by intro h; simp [h] at h1
  have hH := scaledSquaredMellin_analyticAt hX h0
  obtain ⟨g, hg, hPrincipal⟩ := weighted_entire_logDeriv_principal_part
    zetaTimesSMinusOne_entire_differentiable zetaTimesSMinusOne_nontrivial rho hH
  refine ⟨fun z => g z + scaledSquaredMellin X z / (z - 1), ?_, ?_⟩
  · exact hg.add (hH.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hRho1))
  · have hNonzero := entire_eventually_ne_zero zetaTimesSMinusOne_entire_differentiable
      zetaTimesSMinusOne_nontrivial rho
    have hAway : ∀ᶠ z in 𝓝 rho, z ≠ 1 := isOpen_compl_singleton.mem_nhds hRho1
    filter_upwards [hPrincipal, hNonzero,
      hAway.filter_mono nhdsWithin_le_nhds] with z hz hNz hz1
    have hZeta : riemannZeta z ≠ 0 := by
      intro h
      apply hNz
      rw [zetaTimesSMinusOne_entire_eq_mul_riemannZeta hz1, h, mul_zero]
    rw [zetaTimesSMinusOne_logDeriv_eq hz1 hZeta,
      zetaTimesSMinusOne_order_eq_completion h0 h1] at hz
    linear_combination hz

theorem paperSquaredMellin_one : paperSquaredMellin 1 = (13 / 6 : ℂ) := by
  rw [paperSquaredMellin_eq_pieces (s := 1) (by norm_num)]
  norm_num

theorem scaledSquaredMellin_one (X : ℝ) : scaledSquaredMellin X 1 = (13 / 6 : ℂ) * X := by
  rw [scaledSquaredMellin, Complex.cpow_one, paperSquaredMellin_one]
  ring

set_option maxHeartbeats 1000000 in
/-- The actual zeta pole contributes the exact main-term residue `13X/6`. -/
theorem squaredMellin_zeta_pole_principal_part {X : ℝ} (hX : 0 < X) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ),
        -(logDeriv riemannZeta z) * scaledSquaredMellin X z =
          ((13 / 6 : ℂ) * X) / (z - 1) + g z := by
  have hH := scaledSquaredMellin_analyticAt (s := 1) hX (by norm_num)
  have hE : AnalyticAt ℂ zetaTimesSMinusOne_entire 1 :=
    zetaTimesSMinusOne_entire_differentiable.analyticAt 1
  have hEne : zetaTimesSMinusOne_entire 1 ≠ 0 := by simp
  have hLogE : AnalyticAt ℂ (logDeriv zetaTimesSMinusOne_entire) 1 := hE.deriv.div hE hEne
  refine ⟨fun z => dslope (scaledSquaredMellin X) 1 z -
      logDeriv zetaTimesSMinusOne_entire z * scaledSquaredMellin X z, ?_, ?_⟩
  · exact (analyticAt_dslope hH).sub (hLogE.mul hH)
  · have hNonzero : ∀ᶠ z in 𝓝 (1 : ℂ), zetaTimesSMinusOne_entire z ≠ 0 :=
      hE.continuousAt.eventually_ne hEne
    filter_upwards [hNonzero.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz1
    have hZeta : riemannZeta z ≠ 0 := by
      intro h
      apply hz
      rw [zetaTimesSMinusOne_entire_eq_mul_riemannZeta hz1, h, mul_zero]
    have hLog := zetaTimesSMinusOne_logDeriv_eq hz1 hZeta
    rw [dslope_of_ne _ hz1]
    simp only [slope, smul_eq_mul, vsub_eq_sub]
    rw [hLog, scaledSquaredMellin_one]
    field_simp [sub_ne_zero.mpr hz1]
    ring

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperSquaredMellin_differentiableAt
#print axioms GoldbachAudit.PaperA.paperSquaredMellin_differentiableAt
#check GoldbachAudit.PaperA.paperSquaredMellin_analyticAt
#print axioms GoldbachAudit.PaperA.paperSquaredMellin_analyticAt
#check GoldbachAudit.PaperA.scaledSquaredMellin_analyticAt
#print axioms GoldbachAudit.PaperA.scaledSquaredMellin_analyticAt
#check GoldbachAudit.PaperA.entire_analyticOrder_ne_top
#print axioms GoldbachAudit.PaperA.entire_analyticOrder_ne_top
#check GoldbachAudit.PaperA.entire_logDeriv_principal_part
#print axioms GoldbachAudit.PaperA.entire_logDeriv_principal_part
#check GoldbachAudit.PaperA.analyticAt_dslope
#print axioms GoldbachAudit.PaperA.analyticAt_dslope
#check GoldbachAudit.PaperA.weighted_entire_logDeriv_principal_part
#print axioms GoldbachAudit.PaperA.weighted_entire_logDeriv_principal_part
#check GoldbachAudit.PaperA.squaredMellin_completedZeta_principal_part
#print axioms GoldbachAudit.PaperA.squaredMellin_completedZeta_principal_part
#check GoldbachAudit.PaperA.zetaTimesSMinusOne_nontrivial
#print axioms GoldbachAudit.PaperA.zetaTimesSMinusOne_nontrivial
#check GoldbachAudit.PaperA.entire_eventually_ne_zero
#print axioms GoldbachAudit.PaperA.entire_eventually_ne_zero
#check GoldbachAudit.PaperA.zetaTimesSMinusOne_logDeriv_eq
#print axioms GoldbachAudit.PaperA.zetaTimesSMinusOne_logDeriv_eq
#check GoldbachAudit.PaperA.GammaR_analyticAt_of_re_pos
#print axioms GoldbachAudit.PaperA.GammaR_analyticAt_of_re_pos
#check GoldbachAudit.PaperA.zetaTimesSMinusOne_order_eq_completion
#print axioms GoldbachAudit.PaperA.zetaTimesSMinusOne_order_eq_completion
#check GoldbachAudit.PaperA.squaredMellin_zeta_zero_principal_part
#print axioms GoldbachAudit.PaperA.squaredMellin_zeta_zero_principal_part
#check GoldbachAudit.PaperA.paperSquaredMellin_one
#print axioms GoldbachAudit.PaperA.paperSquaredMellin_one
#check GoldbachAudit.PaperA.scaledSquaredMellin_one
#print axioms GoldbachAudit.PaperA.scaledSquaredMellin_one
#check GoldbachAudit.PaperA.squaredMellin_zeta_pole_principal_part
#print axioms GoldbachAudit.PaperA.squaredMellin_zeta_pole_principal_part
