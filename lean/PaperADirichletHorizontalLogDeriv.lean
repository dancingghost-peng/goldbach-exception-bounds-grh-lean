import PaperAHorizontalLogDeriv
import PaperADirichletFiniteContour

/-! Horizontal logarithmic derivative estimates for the actual primitive
nonprincipal Dirichlet completion. -/

noncomputable section
open Complex Complex.Hadamard
open PaperADirichletFoundation
set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperCompletedL_ne_zero_of_height_separated {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {sigma t delta : ℝ}
    (hDelta : 0 < delta)
    (hSeparated : ∀ p : PaperZeroIndex χ, delta ≤ |t - (divisorZeroIndex₀_val p).im|) :
    paperCompletedL χ ((sigma : ℂ) + (t : ℂ) * I) ≠ 0 := by
  intro hZero
  obtain ⟨p, hp⟩ := paperCompletedL_zero_has_index hχ hZero
  have hIm := congrArg Complex.im hp
  norm_num [dirichletZeroPoint] at hIm
  have h := hSeparated p
  rw [hIm, sub_self, abs_zero] at h
  linarith

theorem paperCompletedL_horizontal_difference_le {q : ℕ} [NeZero q]
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive)
    {sigma t delta : ℝ} (hLo : 1 / 4 ≤ sigma) (hHi : sigma ≤ 2)
    (hDelta : 0 < delta) (hDeltaOne : delta ≤ 1)
    (hSeparated : ∀ p : PaperZeroIndex χ, delta ≤ |t - (divisorZeroIndex₀_val p).im|) :
    ‖logDeriv (paperCompletedL χ) ((sigma : ℂ) + (t : ℂ) * I) -
      logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 2 * paperUq q t / delta := by
  let rho : PaperZeroIndex χ → ℂ := dirichletZeroPoint χ
  have hRho (p) : (rho p).re = 1 / 2 :=
    paperCompletedL_zero_re_eq_half grh hχ hPrimitive (paperCompletedL_index_eq_zero hχ p)
  obtain ⟨B, hB⟩ := paperCompletedL_hasSum_logDeriv hχ hPrimitive
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, paperCompletedL χ z ≠ 0 →
      HasSum (fun p : PaperZeroIndex χ => 1 / (z - rho p) + 1 / (rho p - 2))
        (logDeriv (paperCompletedL χ) z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, dirichletZeroPoint, add_sub_cancel_right] using hB z hz
  have hKernel : HasSum (fun p => (3 / 2 : ℝ) /
      ((3 / 2 : ℝ) ^ 2 + (t - (rho p).im) ^ 2))
      (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * I)).re := by
    simpa [rho, dirichletZeroPoint] using paperCompletedL_zeroKernel_hasSum grh hχ hPrimitive t
  have h := logDeriv_strip_difference_le_kernel rho hRho hExpansion hLo hHi hDelta hDeltaOne t
    (by simpa [rho, dirichletZeroPoint] using hSeparated)
    (paperCompletedL_ne_zero_of_height_separated hχ hDelta hSeparated)
    (paperCompletedL_ne_zero_of_one_lt_re χ (by norm_num)) hKernel
  calc
    _ ≤ (4 / delta) * (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * I)).re := h
    _ ≤ (4 / delta) * (paperUq q t / 2) :=
      mul_le_mul_of_nonneg_left (paperCompletedL_logDeriv_re_le_half_Uq hχ t) (by positivity)
    _ = _ := by ring

theorem exists_horizontal_dirichlet_logDeriv_bound {q : ℕ} [NeZero q]
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ sigma t delta : ℝ,
      1 / 4 ≤ sigma → sigma ≤ 2 → 0 < delta → delta ≤ 1 →
      (∀ p : PaperZeroIndex χ, delta ≤ |t - (divisorZeroIndex₀_val p).im|) →
      ‖logDeriv (DirichletCharacter.LFunction χ) ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        2 * paperUq q t / delta + C * Real.log (|t| + 2) + 2 := by
  obtain ⟨C, hC, hPsi⟩ := Complex.exists_norm_digamma_le_log
    (a := (1 / 8 : ℝ)) (b := (3 / 2 : ℝ)) (by norm_num)
  obtain ⟨k, hk, hK⟩ := completedParity_nat χ
  have hkLo : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hkHi : (k : ℝ) ≤ 1 := by rcases hk with hk | hk <;> simp [hk]
  refine ⟨C, hC, ?_⟩
  intro sigma t delta hLo hHi hDelta hDeltaOne hSeparated
  let s : ℂ := (sigma : ℂ) + (t : ℂ) * I
  let s0 : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hsRe : 0 < s.re := by dsimp [s]; norm_num; linarith
  have hPhi : paperCompletedL χ s ≠ 0 := paperCompletedL_ne_zero_of_height_separated hχ hDelta hSeparated
  have hL : DirichletCharacter.LFunction χ s ≠ 0 := by
    intro hz
    exact hPhi ((paperCompletedL_zero_iff χ hsRe).2 hz)
  have hL0 : DirichletCharacter.LFunction χ s0 ≠ 0 := by
    intro hz
    exact paperCompletedL_ne_zero_of_one_lt_re χ (by dsimp [s0]; norm_num)
      ((paperCompletedL_zero_iff χ (by dsimp [s0]; norm_num)).2 hz)
  have hLeft := paperCompletedL_logDeriv_eq hχ hsRe hL
  have hRight := paperCompletedL_logDeriv_eq hχ (s := s0) (by dsimp [s0]; norm_num) hL0
  have hCancel : logDeriv (DirichletCharacter.LFunction χ) s =
      (logDeriv (paperCompletedL χ) s - logDeriv (paperCompletedL χ) s0) +
        logDeriv (DirichletCharacter.LFunction χ) s0 +
          (digamma ((s0 + completedParity χ) / 2) -
            digamma ((s + completedParity χ) / 2)) / 2 := by
    rw [hLeft, hRight]
    ring
  have hDifference := paperCompletedL_horizontal_difference_le grh hχ hPrimitive
    hLo hHi hDelta hDeltaOne hSeparated
  have hEuler : ‖logDeriv (DirichletCharacter.LFunction χ) s0‖ ≤ 2 :=
    norm_LFunction_logDeriv_le_two χ (by dsimp [s0]; norm_num)
  have hPsiBound {w : ℂ} (hReLo : 1 / 4 ≤ w.re) (hReHi : w.re ≤ 2) (hIm : w.im = t) :
      ‖digamma ((w + completedParity χ) / 2)‖ ≤ C * Real.log (|t| + 2) := by
    have hReal : ((w + completedParity χ) / 2).re = (w.re + (k : ℝ)) / 2 := by simp [hK]
    have hImag : ((w + completedParity χ) / 2).im = w.im / 2 := by simp [hK]
    have h := hPsi ((w + completedParity χ) / 2)
      (by rw [hReal]; linarith) (by rw [hReal]; linarith)
    calc
      _ ≤ C * Real.log (|((w + completedParity χ) / 2).im| + 2) := h
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.log_le_log (by positivity)
        rw [hImag, hIm, abs_div]
        norm_num
  have hPsiS : ‖digamma ((s + completedParity χ) / 2)‖ ≤ C * Real.log (|t| + 2) :=
    hPsiBound (by dsimp [s]; simpa using hLo) (by dsimp [s]; simpa using hHi) (by simp [s])
  have hPsiS0 : ‖digamma ((s0 + completedParity χ) / 2)‖ ≤ C * Real.log (|t| + 2) :=
    hPsiBound (by dsimp [s0]; norm_num) (by dsimp [s0]; norm_num) (by simp [s0])
  have hPsiDiff : ‖(digamma ((s0 + completedParity χ) / 2) -
      digamma ((s + completedParity χ) / 2)) / 2‖ ≤ C * Real.log (|t| + 2) := by
    rw [norm_div]
    norm_num
    have h := norm_sub_le (digamma ((s0 + completedParity χ) / 2))
      (digamma ((s + completedParity χ) / 2))
    linarith
  change ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ _
  rw [hCancel]
  calc
    _ ≤ (‖logDeriv (paperCompletedL χ) s - logDeriv (paperCompletedL χ) s0‖ +
        ‖logDeriv (DirichletCharacter.LFunction χ) s0‖) +
        ‖(digamma ((s0 + completedParity χ) / 2) -
          digamma ((s + completedParity χ) / 2)) / 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by dsimp [s, s0] at *; linarith

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.paperCompletedL_horizontal_difference_le
#print axioms GoldbachAudit.PaperA.paperCompletedL_horizontal_difference_le
#check GoldbachAudit.PaperA.exists_horizontal_dirichlet_logDeriv_bound
#print axioms GoldbachAudit.PaperA.exists_horizontal_dirichlet_logDeriv_bound
