import PaperAFiniteRectangleResidue
import PaperASquaredExplicitFormula
import PaperAZeroCounting

/-! The genuine nonprincipal primitive Dirichlet finite rectangle.
The analytic test function is a parameter in this reusable residue theorem. -/

noncomputable section

set_option autoImplicit false

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology
open PaperADirichletFoundation
open PaperARectangleDecomposition PaperAFiniteRectangleResidue

namespace GoldbachAudit.PaperA

variable {q : ℕ} [NeZero q]

def dirichletZeroPoint (χ : DirichletCharacter ℂ q) (p : PaperZeroIndex χ) : ℂ :=
  divisorZeroIndex₀_val p + 2

theorem paperCompletedL_index_eq_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (p : PaperZeroIndex χ) : paperCompletedL χ (dirichletZeroPoint χ p) = 0 := by
  have hg : Differentiable ℂ (fun w : ℂ => paperCompletedL χ (w + 2)) :=
    (paperCompletedL_differentiable hχ).comp (by fun_prop)
  exact indexedZero_eq_zero hg p

theorem paperCompletedL_zero_has_index {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {rho : ℂ} (hZero : paperCompletedL χ rho = 0) :
    ∃ p : PaperZeroIndex χ, dirichletZeroPoint χ p = rho := by
  let g : ℂ → ℂ := fun w => paperCompletedL χ (w + 2)
  have hg : Differentiable ℂ g := (paperCompletedL_differentiable hχ).comp (by fun_prop)
  have hNot : ∃ w, g w ≠ 0 := by
    refine ⟨0, ?_⟩
    simpa [g] using paperCompletedL_two_ne_zero χ
  have hZeroShift : g (rho - 2) = 0 := by simpa [g] using hZero
  have hShiftNe : rho - 2 ≠ 0 := by
    intro h
    have hRho : rho = 2 := sub_eq_zero.mp h
    exact paperCompletedL_two_ne_zero χ (hRho ▸ hZero)
  have hFinite := entire_analyticOrder_ne_top hg hNot (rho - 2)
  have hNatNe : analyticOrderNatAt g (rho - 2) ≠ 0 := by
    intro hNat
    have hOrderZero : analyticOrderAt g (rho - 2) = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hFinite, hNat]
      rfl
    exact ((hg.analyticAt _).analyticOrderAt_eq_zero.mp hOrderZero) hZeroShift
  have hCard := divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hg hShiftNe
  have hNonempty : (divisorZeroIndex₀_fiberFinset g (rho - 2)).Nonempty := by
    apply Finset.card_pos.mp
    rw [hCard]
    exact Nat.pos_of_ne_zero hNatNe
  obtain ⟨p, hp⟩ := hNonempty
  refine ⟨p, ?_⟩
  have hVal : divisorZeroIndex₀_val p = rho - 2 :=
    (mem_divisorZeroIndex₀_fiberFinset g (rho - 2) p).mp hp
  simp only [dirichletZeroPoint, hVal, sub_add_cancel]

def boundedDirichletZeroIndices (χ : DirichletCharacter ℂ q) (T : ℝ) : Set (PaperZeroIndex χ) :=
  {p | |(dirichletZeroPoint χ p).im| < T}

theorem boundedDirichletZeroIndices_finite {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (T : ℝ) :
    (boundedDirichletZeroIndices χ T).Finite := by
  have hFinite := divisorZeroIndex₀_norm_le_finite
    (f := fun w : ℂ => paperCompletedL χ (w + 2)) (U := univ) (T + 2) (by simp)
  apply hFinite.subset
  intro p hp
  have hHeight : |(divisorZeroIndex₀_val p).im| < T := by
    simpa [boundedDirichletZeroIndices, dirichletZeroPoint] using hp
  have hStrip := paperCompletedL_zero_in_strip hχ hPrimitive (paperCompletedL_index_eq_zero hχ p)
  have hReLo : -2 < (divisorZeroIndex₀_val p).re := by
    have h := hStrip.1
    norm_num [dirichletZeroPoint] at h
    linarith
  have hReHi : (divisorZeroIndex₀_val p).re < -1 := by
    have h := hStrip.2
    norm_num [dirichletZeroPoint] at h
    linarith
  have hAbs : |(divisorZeroIndex₀_val p).re| < 2 := by
    rw [abs_of_neg (by linarith : (divisorZeroIndex₀_val p).re < 0)]
    linarith
  have hNorm := Complex.norm_le_abs_re_add_abs_im (divisorZeroIndex₀_val p)
  change ‖divisorZeroIndex₀_val p‖ ≤ T + 2
  linarith

def dirichletHeightPoints {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hPrimitive : χ.IsPrimitive) (T : ℝ) : Finset ℂ :=
  ((boundedDirichletZeroIndices_finite hχ hPrimitive T).toFinset).image (dirichletZeroPoint χ)

theorem mem_dirichletHeightPoints {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hPrimitive : χ.IsPrimitive) (T : ℝ) (rho : ℂ) :
    rho ∈ dirichletHeightPoints hχ hPrimitive T ↔ paperCompletedL χ rho = 0 ∧ |rho.im| < T := by
  classical
  constructor
  · intro h
    obtain ⟨p, hp, hpEq⟩ := Finset.mem_image.mp h
    have hHeight : |(dirichletZeroPoint χ p).im| < T :=
      (boundedDirichletZeroIndices_finite hχ hPrimitive T).mem_toFinset.mp hp
    rw [hpEq] at hHeight
    refine ⟨?_, hHeight⟩
    rw [← hpEq]
    exact paperCompletedL_index_eq_zero hχ p
  · rintro ⟨hZero, hHeight⟩
    obtain ⟨p, hp⟩ := paperCompletedL_zero_has_index hχ hZero
    apply Finset.mem_image.mpr
    refine ⟨p, ?_, hp⟩
    apply (boundedDirichletZeroIndices_finite hχ hPrimitive T).mem_toFinset.mpr
    change |(dirichletZeroPoint χ p).im| < T
    rw [hp]
    exact hHeight

theorem LFunction_order_eq_completion {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {rho : ℂ} (h0 : 0 < rho.re) :
    analyticOrderNatAt (DirichletCharacter.LFunction χ) rho =
      analyticOrderNatAt (paperCompletedL χ) rho := by
  let K : ℂ → ℂ := fun s =>
    (q : ℂ) ^ ((s + completedParity χ) / 2) * Gammaℝ (s + completedParity χ)
  have hArg : 0 < (rho + completedParity χ).re := by
    simp only [add_re]
    linarith [completedParity_re_nonneg χ]
  have hGamma : AnalyticAt ℂ (fun s : ℂ => Gammaℝ (s + completedParity χ)) rho :=
    AnalyticAt.comp (f := fun s : ℂ => s + completedParity χ)
      (GammaR_analyticAt_of_re_pos hArg) (analyticAt_id.add analyticAt_const)
  have hK : AnalyticAt ℂ K rho := (conductorFactor_differentiable χ).analyticAt rho |>.mul hGamma
  have hKne : K rho ≠ 0 :=
    mul_ne_zero (conductorFactor_ne_zero χ rho) (Gammaℝ_ne_zero_of_re_pos hArg)
  have hNear : paperCompletedL χ =ᶠ[𝓝 rho]
      fun s => K s * DirichletCharacter.LFunction χ s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h0] with s hs
    rw [paperCompletedL_eq_gamma χ hs]
  have hOrder := analyticOrderAt_congr hNear
  change analyticOrderAt (paperCompletedL χ) rho =
    analyticOrderAt (K * DirichletCharacter.LFunction χ) rho at hOrder
  rw [analyticOrderAt_mul hK ((DirichletCharacter.differentiable_LFunction hχ).analyticAt rho),
    hK.analyticOrderAt_eq_zero.mpr hKne, zero_add] at hOrder
  unfold analyticOrderNatAt
  rw [hOrder]

theorem LFunction_weighted_zero_principal_part {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {rho : ℂ} (h0 : 0 < rho.re) {H : ℂ → ℂ} (hH : AnalyticAt ℂ H rho) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g rho ∧
      ∀ᶠ z in 𝓝[≠] rho,
        -(logDeriv (DirichletCharacter.LFunction χ) z) * H z =
          -((analyticOrderNatAt (paperCompletedL χ) rho : ℂ) * H rho) / (z - rho) + g z := by
  have hNot : ∃ z, DirichletCharacter.LFunction χ z ≠ 0 := by
    refine ⟨2, ?_⟩
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)
  simpa only [LFunction_order_eq_completion hχ h0] using
    weighted_entire_logDeriv_principal_part
      (DirichletCharacter.differentiable_LFunction hχ) hNot rho hH

theorem dirichletContour_truncated_residue {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (grh : PrimitiveDirichletGRH)
    {T : ℝ} (hT : 0 < T)
    (hAvoid : ∀ rho : ℂ, paperCompletedL χ rho = 0 → |rho.im| ≠ T)
    (H : ℂ → ℂ) (hH : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ H s) :
    realBoundary (fun s => -(logDeriv (DirichletCharacter.LFunction χ) s) * H s)
        (1 / 4) 2 (-T) T =
      ((2 * Real.pi : ℂ) * I) *
        (∑ rho ∈ dirichletHeightPoints hχ hPrimitive T,
          -((analyticOrderNatAt (paperCompletedL χ) rho : ℂ) * H rho)) := by
  have hInside : ∀ p ∈ dirichletHeightPoints hχ hPrimitive T,
      p.re ∈ Ioo (1 / 4 : ℝ) 2 ∧ p.im ∈ Ioo (-T) T := by
    intro p hp
    have hInfo := (mem_dirichletHeightPoints hχ hPrimitive T p).mp hp
    have hRe := paperCompletedL_zero_re_eq_half grh hχ hPrimitive hInfo.1
    exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp hInfo.2⟩
  have hPrincipal : ∀ p ∈ dirichletHeightPoints hχ hPrimitive T,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
        ∀ᶠ z in 𝓝[≠] p,
          -(logDeriv (DirichletCharacter.LFunction χ) z) * H z =
            -((analyticOrderNatAt (paperCompletedL χ) p : ℂ) * H p) / (z - p) + g z := by
    intro p hp
    have h0 := (paperCompletedL_zero_in_strip hχ hPrimitive
      ((mem_dirichletHeightPoints hχ hPrimitive T p).mp hp).1).1
    exact LFunction_weighted_zero_principal_part hχ h0 (hH p h0)
  have hAway : ∀ z ∈ uIcc (1 / 4 : ℝ) 2 ×ℂ uIcc (-T) T,
      z ∉ dirichletHeightPoints hχ hPrimitive T →
        AnalyticAt ℂ (fun s => -(logDeriv (DirichletCharacter.LFunction χ) s) * H s) z := by
    intro z hz hzS
    have hRect : z.re ∈ Icc (1 / 4 : ℝ) 2 ∧ z.im ∈ Icc (-T) T := by
      simpa only [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2),
        uIcc_of_le (by linarith : -T ≤ T), mem_reProdIm] using hz
    have hz0 : 0 < z.re := by linarith [hRect.1.1]
    have hL : DirichletCharacter.LFunction χ z ≠ 0 := by
      intro hZero
      have hCompletionZero := (paperCompletedL_zero_iff χ hz0).mpr hZero
      have hHeightLe : |z.im| ≤ T := abs_le.mpr hRect.2
      have hHeightLt : |z.im| < T := by
        rcases lt_or_eq_of_le hHeightLe with h | h
        · exact h
        · exact False.elim (hAvoid z hCompletionZero h)
      exact hzS ((mem_dirichletHeightPoints hχ hPrimitive T z).mpr ⟨hCompletionZero, hHeightLt⟩)
    have hAnalyticL := (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
    exact ((hAnalyticL.deriv.div hAnalyticL hL).neg).mul (hH z hz0)
  exact realBoundary_finite_residue (dirichletHeightPoints hχ hPrimitive T)
    (fun rho => -((analyticOrderNatAt (paperCompletedL χ) rho : ℂ) * H rho))
    (fun s => -(logDeriv (DirichletCharacter.LFunction χ) s) * H s)
    (1 / 4) 2 (-T) T hInside hAway hPrincipal

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperCompletedL_zero_has_index
#print axioms GoldbachAudit.PaperA.paperCompletedL_zero_has_index
#check GoldbachAudit.PaperA.boundedDirichletZeroIndices_finite
#print axioms GoldbachAudit.PaperA.boundedDirichletZeroIndices_finite
#check GoldbachAudit.PaperA.LFunction_order_eq_completion
#print axioms GoldbachAudit.PaperA.LFunction_order_eq_completion
#check GoldbachAudit.PaperA.LFunction_weighted_zero_principal_part
#print axioms GoldbachAudit.PaperA.LFunction_weighted_zero_principal_part
#check GoldbachAudit.PaperA.dirichletContour_truncated_residue
#print axioms GoldbachAudit.PaperA.dirichletContour_truncated_residue
