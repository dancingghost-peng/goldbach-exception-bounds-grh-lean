import PaperASquaredContour

noncomputable section
set_option autoImplicit false
open Complex Complex.Hadamard Set
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
namespace GoldbachAudit.PaperA

set_option maxHeartbeats 1000000 in
theorem zetaTest_zero_principal_part {H : ℂ → ℂ} {rho : ℂ}
    (hH : AnalyticAt ℂ H rho) (hZero : PaperAZetaFoundation.paperZetaCompletion rho = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g rho ∧
      ∀ᶠ z in 𝓝[≠] rho,
        -(logDeriv riemannZeta z) * H z =
          -((analyticOrderNatAt PaperAZetaFoundation.paperZetaCompletion rho : ℂ) *
            H rho) / (z - rho) + g z := by
  obtain ⟨h0, h1⟩ := PaperAZetaFoundation.paperZetaCompletion_zero_in_strip hZero
  have hRho1 : rho ≠ 1 := by intro h; simp [h] at h1
  obtain ⟨g, hg, hPrincipal⟩ := weighted_entire_logDeriv_principal_part
    zetaTimesSMinusOne_entire_differentiable zetaTimesSMinusOne_nontrivial rho hH
  refine ⟨fun z => g z + H z / (z - 1), ?_, ?_⟩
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

set_option maxHeartbeats 1000000 in
theorem zetaTest_pole_principal_part {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ),
        -(logDeriv riemannZeta z) * H z =
          H 1 / (z - 1) + g z := by
  have hE : AnalyticAt ℂ zetaTimesSMinusOne_entire 1 :=
    zetaTimesSMinusOne_entire_differentiable.analyticAt 1
  have hEne : zetaTimesSMinusOne_entire 1 ≠ 0 := by simp
  have hLogE : AnalyticAt ℂ (logDeriv zetaTimesSMinusOne_entire) 1 := hE.deriv.div hE hEne
  refine ⟨fun z => dslope (H) 1 z -
      logDeriv zetaTimesSMinusOne_entire z * H z, ?_, ?_⟩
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
    rw [hLog]
    field_simp [sub_ne_zero.mpr hz1]
    ring

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.zetaTest_pole_principal_part
#print axioms GoldbachAudit.PaperA.zetaTest_pole_principal_part
