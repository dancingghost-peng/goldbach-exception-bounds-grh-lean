import PaperAFiniteRectangleResidue
import PaperAZetaZeroEnumeration

/-!
The genuine finite-height squared-weight contour identity. The pole set
is constructed from the actual divisor-zero index, proved finite and
proved to contain every completion zero at the indicated heights.
-/

noncomputable section

set_option autoImplicit false

open Complex Complex.Hadamard MeasureTheory Set
open scoped Topology
open PaperADirichletFoundation PaperAZetaFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue

namespace GoldbachAudit.PaperA

def zetaZeroPoint (p : PaperZetaZeroIndex) : ℂ := divisorZeroIndex₀_val p + 2

def boundedZetaZeroIndices (T : ℝ) : Set PaperZetaZeroIndex :=
  {p | |(zetaZeroPoint p).im| < T}

theorem boundedZetaZeroIndices_finite (grh : PrimitiveDirichletGRH) (T : ℝ) :
    (boundedZetaZeroIndices T).Finite := by
  have hFinite := divisorZeroIndex₀_norm_le_finite
    (f := fun w : ℂ => paperZetaCompletion (w + 2)) (U := univ) (T + 2) (by simp)
  apply hFinite.subset
  intro p hp
  have hHeight : |(divisorZeroIndex₀_val p).im| < T := by
    simpa [boundedZetaZeroIndices, zetaZeroPoint] using hp
  have hRe := paperZetaCompletion_zero_re_eq_half grh (paperZetaCompletion_index_eq_zero p)
  have hValRe : (divisorZeroIndex₀_val p).re = -3 / 2 := by
    norm_num at hRe
    linarith
  have hNorm := Complex.norm_le_abs_re_add_abs_im (divisorZeroIndex₀_val p)
  rw [hValRe] at hNorm
  norm_num at hNorm
  change ‖divisorZeroIndex₀_val p‖ ≤ T + 2
  linarith

def zetaHeightPoints (grh : PrimitiveDirichletGRH) (T : ℝ) : Finset ℂ :=
  ((boundedZetaZeroIndices_finite grh T).toFinset).image zetaZeroPoint

theorem mem_zetaHeightPoints (grh : PrimitiveDirichletGRH) (T : ℝ) (rho : ℂ) :
    rho ∈ zetaHeightPoints grh T ↔ paperZetaCompletion rho = 0 ∧ |rho.im| < T := by
  classical
  constructor
  · intro h
    obtain ⟨p, hp, hpEq⟩ := Finset.mem_image.mp h
    have hHeight : |(zetaZeroPoint p).im| < T :=
      (boundedZetaZeroIndices_finite grh T).mem_toFinset.mp hp
    rw [hpEq] at hHeight
    refine ⟨?_, hHeight⟩
    rw [← hpEq]
    exact paperZetaCompletion_index_eq_zero p
  · rintro ⟨hZero, hHeight⟩
    obtain ⟨p, hp⟩ := paperZetaCompletion_zero_has_index hZero
    apply Finset.mem_image.mpr
    refine ⟨p, ?_, hp⟩
    apply (boundedZetaZeroIndices_finite grh T).mem_toFinset.mpr
    change |(divisorZeroIndex₀_val p + 2).im| < T
    rw [hp]
    exact hHeight

theorem one_not_mem_zetaHeightPoints (grh : PrimitiveDirichletGRH) (T : ℝ) :
    (1 : ℂ) ∉ zetaHeightPoints grh T := by
  intro h
  have hZero := ((mem_zetaHeightPoints grh T 1).mp h).1
  rw [paperZetaCompletion_one] at hZero
  norm_num at hZero

def squaredPoleFinset (grh : PrimitiveDirichletGRH) (T : ℝ) : Finset ℂ :=
  insert 1 (zetaHeightPoints grh T)

def squaredContourIntegrand (X : ℝ) (s : ℂ) : ℂ :=
  -(logDeriv riemannZeta s) * scaledSquaredMellin X s

def squaredPoleResidue (X : ℝ) (rho : ℂ) : ℂ :=
  if rho = 1 then (13 / 6 : ℂ) * X else
    -((analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho)

theorem sum_squaredPoleResidue (grh : PrimitiveDirichletGRH) (T X : ℝ) :
    (∑ rho ∈ squaredPoleFinset grh T, squaredPoleResidue X rho) =
      (13 / 6 : ℂ) * X - ∑ rho ∈ zetaHeightPoints grh T,
        (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho := by
  classical
  rw [squaredPoleFinset, Finset.sum_insert (one_not_mem_zetaHeightPoints grh T)]
  have hSum : (∑ rho ∈ zetaHeightPoints grh T, squaredPoleResidue X rho) =
      -(∑ rho ∈ zetaHeightPoints grh T,
        (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro rho hp
    have hp1 : rho ≠ 1 := by intro h; exact one_not_mem_zetaHeightPoints grh T (h ▸ hp)
    simp only [squaredPoleResidue, ite_eq_right hp1]
  have hOne : squaredPoleResidue X 1 = (13 / 6 : ℂ) * X := by simp [squaredPoleResidue]
  rw [hSum, hOne]
  ring

set_option maxHeartbeats 1500000 in
/-- The actual finite-height rectangle has exactly the pole and zero residues stated in the paper. -/
theorem squaredContour_truncated_residue {X T : ℝ} (hX : 0 < X) (hT : 0 < T)
    (grh : PrimitiveDirichletGRH)
    (hAvoid : ∀ rho : ℂ, paperZetaCompletion rho = 0 → |rho.im| ≠ T) :
    realBoundary (squaredContourIntegrand X) (1 / 4) 2 (-T) T =
      ((2 * Real.pi : ℂ) * I) * ((13 / 6 : ℂ) * X -
        ∑ rho ∈ zetaHeightPoints grh T,
          (analyticOrderNatAt paperZetaCompletion rho : ℂ) * scaledSquaredMellin X rho) := by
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
        ∀ᶠ z in 𝓝[≠] p, squaredContourIntegrand X z = squaredPoleResidue X p / (z - p) + g z := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hp | hp
    · subst p
      simpa [squaredContourIntegrand, squaredPoleResidue] using
        squaredMellin_zeta_pole_principal_part hX
    · have hInfo := (mem_zetaHeightPoints grh T p).mp hp
      have hp1 : p ≠ 1 := by intro h; exact one_not_mem_zetaHeightPoints grh T (h ▸ hp)
      simpa only [squaredContourIntegrand, squaredPoleResidue, ite_eq_right hp1] using
        squaredMellin_zeta_zero_principal_part hX hInfo.1
  have hAway : ∀ z ∈ uIcc (1 / 4 : ℝ) 2 ×ℂ uIcc (-T) T,
      z ∉ squaredPoleFinset grh T → AnalyticAt ℂ (squaredContourIntegrand X) z := by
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
      (scaledSquaredMellin_analyticAt hX (by linarith [hRect.1.1]))
  have h := realBoundary_finite_residue (squaredPoleFinset grh T) (squaredPoleResidue X)
    (squaredContourIntegrand X) (1 / 4) 2 (-T) T hInside hAway hPrincipal
  rw [sum_squaredPoleResidue] at h
  exact h

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.boundedZetaZeroIndices_finite
#print axioms GoldbachAudit.PaperA.boundedZetaZeroIndices_finite
#check GoldbachAudit.PaperA.mem_zetaHeightPoints
#print axioms GoldbachAudit.PaperA.mem_zetaHeightPoints
#check GoldbachAudit.PaperA.one_not_mem_zetaHeightPoints
#print axioms GoldbachAudit.PaperA.one_not_mem_zetaHeightPoints
#check GoldbachAudit.PaperA.sum_squaredPoleResidue
#print axioms GoldbachAudit.PaperA.sum_squaredPoleResidue
#check GoldbachAudit.PaperA.squaredContour_truncated_residue
#print axioms GoldbachAudit.PaperA.squaredContour_truncated_residue
