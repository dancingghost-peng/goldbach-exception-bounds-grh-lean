import PaperAZetaTestPrincipalParts

noncomputable section
set_option autoImplicit false
open Complex Complex.Hadamard MeasureTheory Set
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue
namespace GoldbachAudit.PaperA

def zetaTestContourIntegrand (H : ℂ → ℂ) (s : ℂ) : ℂ := -(logDeriv riemannZeta s) * H s

def zetaTestPoleResidue (H : ℂ → ℂ) (rho : ℂ) : ℂ :=
  if rho = 1 then H 1 else
    -((analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho)

theorem sum_zetaTestPoleResidue (grh : PrimitiveDirichletGRH) (T : ℝ) (H : ℂ → ℂ) :
    (∑ rho ∈ squaredPoleFinset grh T, zetaTestPoleResidue H rho) =
      H 1 - ∑ rho ∈ zetaHeightPoints grh T,
        (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho := by
  classical
  rw [squaredPoleFinset, Finset.sum_insert (one_not_mem_zetaHeightPoints grh T)]
  have hSum : (∑ rho ∈ zetaHeightPoints grh T, zetaTestPoleResidue H rho) =
      -(∑ rho ∈ zetaHeightPoints grh T,
        (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro rho hp
    have hp1 : rho ≠ 1 := by intro h; exact one_not_mem_zetaHeightPoints grh T (h ▸ hp)
    simp only [zetaTestPoleResidue, ite_eq_right hp1]
  have hOne : zetaTestPoleResidue H 1 = H 1 := by simp [zetaTestPoleResidue]
  rw [hSum, hOne]
  ring

set_option maxHeartbeats 1500000 in
/-- The actual finite-height rectangle has exactly the pole and zero residues stated in the paper. -/
theorem zetaTestContour_truncated_residue {T : ℝ}
    (H : ℂ → ℂ) (hAnalytic : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ H s) (hT : 0 < T)
    (grh : PrimitiveDirichletGRH)
    (hAvoid : ∀ rho : ℂ, paperZetaCompletion rho = 0 → |rho.im| ≠ T) :
    realBoundary (zetaTestContourIntegrand H) (1 / 4) 2 (-T) T =
      ((2 * Real.pi : ℂ) * I) * (H 1 -
        ∑ rho ∈ zetaHeightPoints grh T,
          (analyticOrderNatAt paperZetaCompletion rho : ℂ) * H rho) := by
  have hInside : ∀ p ∈ squaredPoleFinset grh T,
      p.re ∈ Ioo (1 / 4 : ℝ) 2 ∧ p.im ∈ Ioo (-T) T := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hp | hp
    · subst p
      norm_num
      exact hT
    · have hInfo := (mem_zetaHeightPoints grh T p).mp hp
      have hRe := paperZetaCompletion_zero_re_eq_half grh hInfo.1
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      exact abs_lt.mp hInfo.2
  have hPrincipal : ∀ p ∈ squaredPoleFinset grh T,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
        ∀ᶠ z in 𝓝[≠] p, zetaTestContourIntegrand H z = zetaTestPoleResidue H p / (z - p) + g z := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hp | hp
    · subst p
      simpa [zetaTestContourIntegrand, zetaTestPoleResidue] using
        zetaTest_pole_principal_part (hAnalytic 1 (by norm_num))
    · have hInfo := (mem_zetaHeightPoints grh T p).mp hp
      have hp1 : p ≠ 1 := by intro h; exact one_not_mem_zetaHeightPoints grh T (h ▸ hp)
      simpa only [zetaTestContourIntegrand, zetaTestPoleResidue, ite_eq_right hp1] using
        zetaTest_zero_principal_part
          (hAnalytic p (paperZetaCompletion_zero_in_strip hInfo.1).1) hInfo.1
  have hAway : ∀ z ∈ uIcc (1 / 4 : ℝ) 2 ×ℂ uIcc (-T) T,
      z ∉ squaredPoleFinset grh T → AnalyticAt ℂ (zetaTestContourIntegrand H) z := by
    intro z hz hzS
    have hRect : z.re ∈ Icc (1 / 4 : ℝ) 2 ∧ z.im ∈ Icc (-T) T := by
      simpa only [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2),
        uIcc_of_le (by linarith : -T ≤ T), mem_reProdIm] using hz
    have hz1 : z ≠ 1 := by
      intro h
      apply hzS
      simp [squaredPoleFinset, h]
    have hZeta : riemannZeta z ≠ 0 := by
      intro hZero
      have hReLt : z.re < 1 := by
        by_contra h
        exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt h) hZero
      have hCompZero := (paperZetaCompletion_zero_iff (by linarith [hRect.1.1]) hReLt).mpr hZero
      have hHeightLe : |z.im| ≤ T := abs_le.mpr hRect.2
      have hHeightLt : |z.im| < T := by
        rcases lt_or_eq_of_le hHeightLe with h | h
        · exact h
        · exact False.elim (hAvoid z hCompZero h)
      apply hzS
      exact Finset.mem_insert_of_mem ((mem_zetaHeightPoints grh T z).mpr ⟨hCompZero, hHeightLt⟩)
    have hAnalyticZeta : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hz1
    exact ((hAnalyticZeta.deriv.div hAnalyticZeta hZeta).neg).mul
      (hAnalytic z (by linarith [hRect.1.1]))
  have h := realBoundary_finite_residue (squaredPoleFinset grh T) (zetaTestPoleResidue H)
    (zetaTestContourIntegrand H) (1 / 4) 2 (-T) T hInside hAway hPrincipal
  rw [sum_zetaTestPoleResidue] at h
  exact h

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.zetaTestContour_truncated_residue
#print axioms GoldbachAudit.PaperA.zetaTestContour_truncated_residue
