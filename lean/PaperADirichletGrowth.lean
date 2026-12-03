import DirichletCompletedAudit
import PaperADirichletLBound
import PaperAGammaGrowth

/-!
Order-one growth and Hadamard factorization for the actual nonprincipal
primitive Dirichlet completion. The conductor normalization agrees with
the Paper A audit. Constants in these qualitative growth estimates may
depend on the fixed character and on epsilon.
-/

set_option autoImplicit false

namespace PaperADirichletFoundation

open Complex

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem completedParity_norm_le_one (χ : DirichletCharacter ℂ q) :
    ‖completedParity χ‖ ≤ 1 := by
  classical
  unfold completedParity
  split_ifs <;> norm_num

theorem one_add_norm_le_rpow {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    1 + ‖z‖ ≤ (1 + ‖z‖) ^ ((1 : ℝ) + ε) := by
  calc
    _ = (1 + ‖z‖) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by linarith)

theorem shifted_norm_rpow_le {p : ℝ} (hp : 0 ≤ p) {z k : ℂ} (hk : ‖k‖ ≤ 1) :
    (1 + ‖z + k‖) ^ p ≤ (2 : ℝ) ^ p * (1 + ‖z‖) ^ p := by
  calc
    _ ≤ (2 * (1 + ‖z‖)) ^ p :=
      Real.rpow_le_rpow (by positivity)
        (by nlinarith [norm_add_le z k, norm_nonneg z]) hp
    _ = _ := Real.mul_rpow (by norm_num) (by positivity)

theorem reflected_norm_rpow_le {p : ℝ} (hp : 0 ≤ p) (z : ℂ) :
    (1 + ‖1 - z‖) ^ p ≤ (2 : ℝ) ^ p * (1 + ‖z‖) ^ p := by
  calc
    _ ≤ (2 * (1 + ‖z‖)) ^ p :=
      Real.rpow_le_rpow (by positivity)
        (by have h := norm_sub_le (1 : ℂ) z; norm_num at h; linarith [norm_nonneg z]) hp
    _ = _ := Real.mul_rpow (by norm_num) (by positivity)

/-- Qualitative growth of the elementary conductor factor. -/
theorem conductorFactor_growth (χ : DirichletCharacter ℂ q) {ε : ℝ}
    (hε : 0 < ε) (s : ℂ) :
    ‖(q : ℂ) ^ ((s + completedParity χ) / 2)‖ ≤
      Real.exp (Real.log (q : ℝ) * (1 + ‖s‖) ^ ((1 : ℝ) + ε)) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hk : (completedParity χ).re ≤ 1 :=
    (Complex.re_le_norm _).trans (completedParity_norm_le_one χ)
  have hExponent : ((s + completedParity χ) / 2).re ≤ 1 + ‖s‖ := by
    simp only [Complex.div_ofNat_re, Complex.add_re]
    linarith [Complex.re_le_norm s, norm_nonneg s]
  rw [Complex.norm_natCast_cpow_of_pos (NeZero.pos q), Real.rpow_def_of_pos hq]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left
    (hExponent.trans (one_add_norm_le_rpow hε s)) (Real.log_natCast_nonneg q)

/-- Reflection turns growth estimates for chi and its inverse on Re s >= 1/2
into a bound throughout the plane. -/
theorem paperCompletedL_growth_of_halfPlaneEstimates
    {χ : DirichletCharacter ℂ q} (hPrimitive : χ.IsPrimitive)
    (hHalf : ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ z : ℂ,
      (1 / 2 : ℝ) ≤ z.re →
      ‖paperCompletedL χ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ((1 : ℝ) + ε)))
    (hHalfInv : ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ z : ℂ,
      (1 / 2 : ℝ) ≤ z.re →
      ‖paperCompletedL χ⁻¹ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ((1 : ℝ) + ε))) :
    CompletionGrowth χ := by
  intro ε hε
  obtain ⟨C, hC, hBound⟩ := hHalf ε hε
  obtain ⟨D, hD, hBoundInv⟩ := hHalfInv ε hε
  let R : ℝ := ‖DirichletCharacter.rootNumber χ‖ + 1
  let K : ℝ := max C (R + D * (2 : ℝ) ^ ((1 : ℝ) + ε))
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 < K := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro z
  by_cases hz : (1 / 2 : ℝ) ≤ z.re
  · exact (hBound z hz).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hw : (1 / 2 : ℝ) ≤ (1 - z).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hFactor : paperCompletedL χ z =
        DirichletCharacter.rootNumber χ * paperCompletedL χ⁻¹ (1 - z) := by
      simpa only [sub_sub_cancel] using paperCompletedL_one_sub hPrimitive (1 - z)
    have hRoot : ‖DirichletCharacter.rootNumber χ‖ ≤
        Real.exp (R * (1 + ‖z‖) ^ ((1 : ℝ) + ε)) := by
      have hBase : 1 ≤ (1 + ‖z‖) ^ ((1 : ℝ) + ε) :=
        Real.one_le_rpow (by linarith [norm_nonneg z]) (by linarith)
      have hRootExp : ‖DirichletCharacter.rootNumber χ‖ ≤ Real.exp R := by
        have h := Real.add_one_le_exp R
        dsimp [R] at *
        linarith
      exact hRootExp.trans (Real.exp_le_exp.mpr
        (by nlinarith [mul_le_mul_of_nonneg_left hBase hR.le]))
    have hInv : ‖paperCompletedL χ⁻¹ (1 - z)‖ ≤
        Real.exp ((D * (2 : ℝ) ^ ((1 : ℝ) + ε)) *
          (1 + ‖z‖) ^ ((1 : ℝ) + ε)) := by
      apply (hBoundInv (1 - z) hw).trans
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left
        (reflected_norm_rpow_le (by linarith : 0 ≤ (1 : ℝ) + ε) z) hD.le
      simpa only [mul_assoc] using h
    calc
      _ = ‖DirichletCharacter.rootNumber χ‖ * ‖paperCompletedL χ⁻¹ (1 - z)‖ := by
        rw [hFactor, norm_mul]
      _ ≤ Real.exp (R * (1 + ‖z‖) ^ ((1 : ℝ) + ε)) *
          Real.exp ((D * (2 : ℝ) ^ ((1 : ℝ) + ε)) *
            (1 + ‖z‖) ^ ((1 : ℝ) + ε)) :=
        mul_le_mul hRoot hInv (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((R + D * (2 : ℝ) ^ ((1 : ℝ) + ε)) *
          (1 + ‖z‖) ^ ((1 : ℝ) + ε)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Partial summation for L and the proved Gamma bound give right-half-plane
growth of the actual completion. -/
theorem paperCompletedL_halfPlane_growth {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re →
      ‖paperCompletedL χ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ((1 : ℝ) + ε)) := by
  obtain ⟨G, hG, hGamma⟩ := PaperAGammaGrowth.gammaR_halfPlane_growth ε hε
  let C : ℝ := Real.log (q : ℝ) + G * (2 : ℝ) ^ ((1 : ℝ) + ε) + 4 * q
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hLog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro z hz
  have hShift : (1 / 2 : ℝ) ≤ (z + completedParity χ).re := by
    simp only [Complex.add_re]
    linarith [completedParity_re_nonneg χ]
  have hGammaBound : ‖Complex.Gammaℝ (z + completedParity χ)‖ ≤
      Real.exp ((G * (2 : ℝ) ^ ((1 : ℝ) + ε)) *
        (1 + ‖z‖) ^ ((1 : ℝ) + ε)) := by
    apply (hGamma (z + completedParity χ) hShift).trans
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left
      (shifted_norm_rpow_le (z := z) (by linarith : 0 ≤ (1 : ℝ) + ε)
        (completedParity_norm_le_one χ)) hG.le
    simpa only [mul_assoc] using h
  have hLBound : ‖DirichletCharacter.LFunction χ z‖ ≤
      Real.exp ((4 * (q : ℝ)) * (1 + ‖z‖) ^ ((1 : ℝ) + ε)) := by
    calc
      _ ≤ 1 + 4 * (q : ℝ) * ‖z‖ :=
        PaperADirichletLBound.norm_LFunction_le_linear χ hχ hz
      _ ≤ Real.exp (4 * (q : ℝ) * ‖z‖) := by
        simpa only [add_comm] using Real.add_one_le_exp (4 * (q : ℝ) * ‖z‖)
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)).trans
          (one_add_norm_le_rpow hε z)) (by positivity))
  have hConductor := conductorFactor_growth χ hε z
  calc
    _ = ‖(q : ℂ) ^ ((z + completedParity χ) / 2)‖ *
        ‖Complex.Gammaℝ (z + completedParity χ)‖ *
        ‖DirichletCharacter.LFunction χ z‖ := by
      rw [paperCompletedL_eq_gamma χ (by linarith : 0 < z.re)]
      simp only [norm_mul]
    _ ≤ (Real.exp (Real.log (q : ℝ) * (1 + ‖z‖) ^ ((1 : ℝ) + ε)) *
          Real.exp ((G * (2 : ℝ) ^ ((1 : ℝ) + ε)) *
            (1 + ‖z‖) ^ ((1 : ℝ) + ε))) *
          Real.exp ((4 * (q : ℝ)) * (1 + ‖z‖) ^ ((1 : ℝ) + ε)) := by
      exact mul_le_mul
        (mul_le_mul hConductor hGammaBound (norm_nonneg _) (Real.exp_pos _).le)
        hLBound (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [C]
      ring

/-- The order-one growth obligation is discharged for each actual
nonprincipal primitive character. -/
theorem paperCompletedL_growth {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) : CompletionGrowth χ := by
  have hInv : χ⁻¹ ≠ 1 := by
    intro h
    apply hχ
    have hi := congrArg (fun ψ : DirichletCharacter ℂ q => ψ⁻¹) h
    simpa using hi
  exact paperCompletedL_growth_of_halfPlaneEstimates hPrimitive
    (fun ε hε => paperCompletedL_halfPlane_growth hχ ε hε)
    (fun ε hε => paperCompletedL_halfPlane_growth hInv ε hε)

theorem paperCompletedL_order_one {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) :
    Complex.Hadamard.EntireOfOrderAtMost 1 (paperCompletedL χ) :=
  ⟨paperCompletedL_differentiable hχ, paperCompletedL_growth hχ hPrimitive⟩

/-- Hadamard factorization with all finite-order inputs proved for the
actual completion. -/
theorem paperCompletedL_factorization {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) :
    ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧ ∀ z : ℂ,
      paperCompletedL χ z = Complex.exp (Polynomial.eval (z - 2) P) *
        Complex.Hadamard.divisorCanonicalProduct 1
          (fun w : ℂ => paperCompletedL χ (w + 2)) Set.univ (z - 2) :=
  paperCompletedL_factorization_of_growth hχ (paperCompletedL_growth hχ hPrimitive)

theorem paperCompletedL_zeros_summable {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) :
    Summable (fun p : Complex.Hadamard.divisorZeroIndex₀ (paperCompletedL χ) Set.univ =>
      ‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹ ^ 2) :=
  paperCompletedL_zeros_summable_of_growth hχ (paperCompletedL_growth hχ hPrimitive)

end PaperADirichletFoundation

#check PaperADirichletFoundation.paperCompletedL_growth
#print axioms PaperADirichletFoundation.paperCompletedL_growth
#check PaperADirichletFoundation.paperCompletedL_order_one
#print axioms PaperADirichletFoundation.paperCompletedL_order_one
#check PaperADirichletFoundation.paperCompletedL_factorization
#print axioms PaperADirichletFoundation.paperCompletedL_factorization
#check PaperADirichletFoundation.paperCompletedL_zeros_summable
#print axioms PaperADirichletFoundation.paperCompletedL_zeros_summable
