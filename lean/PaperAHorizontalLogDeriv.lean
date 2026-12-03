import PaperAHeightSelection
import PaperADirichletLogDerivDifference
import PaperAZetaZeroEnumeration

/-!
Bounds on an entire horizontal strip at heights separated from all genuine
zeros.  The separation is subsequently supplied by the actual height
selection, not by an unproved zero-free-line hypothesis.
-/

noncomputable section

open Complex Complex.Hadamard

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem reciprocal_strip_difference_le_kernel {rho : ℂ} (hRho : rho.re = 1 / 2)
    {sigma delta : ℝ} (hLo : 1 / 4 ≤ sigma) (hHi : sigma ≤ 2)
    (hDelta : 0 < delta) (hDeltaOne : delta ≤ 1) (t : ℝ)
    (hSeparated : delta ≤ |t - rho.im|) :
    ‖1 / ((sigma : ℂ) + (t : ℂ) * I - rho) -
      1 / ((2 : ℂ) + (t : ℂ) * I - rho)‖ ≤
        (4 / delta) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - rho.im) ^ 2)) := by
  let a : ℂ := (sigma : ℂ) + (t : ℂ) * I - rho
  let b : ℂ := (2 : ℂ) + (t : ℂ) * I - rho
  have hIm : |t - rho.im| ≤ ‖a‖ := by
    simpa only [a, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
      mul_one, mul_zero, add_zero, zero_add, sub_zero] using Complex.abs_im_le_norm a
  have hANorm : 0 < ‖a‖ := hDelta.trans_le (hSeparated.trans hIm)
  have hA : a ≠ 0 := norm_pos_iff.mp hANorm
  have hB : b ≠ 0 := by
    intro hz
    have hRe := congrArg Complex.re hz
    norm_num [b, hRho] at hRe
  have hBNorm : 0 < ‖b‖ := norm_pos_iff.mpr hB
  have hDistance : ‖b - a‖ ≤ 7 / 4 := by
    have hEq : b - a = ((2 - sigma : ℝ) : ℂ) := by dsimp [a, b]; push_cast; ring
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 - sigma)]
    linarith
  have hTriangle : ‖b‖ ≤ ‖a‖ + 7 / 4 := by
    calc
      _ = ‖a + (b - a)‖ := by congr 1; ring
      _ ≤ ‖a‖ + ‖b - a‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl hDistance
  have hDeltaA : delta * ‖a‖ ≤ ‖a‖ := by nlinarith [norm_nonneg a]
  have hRatio : delta * ‖b‖ ≤ (11 / 4 : ℝ) * ‖a‖ := by
    have h := mul_le_mul_of_nonneg_left hTriangle hDelta.le
    nlinarith [hSeparated.trans hIm]
  have hDifference : 1 / a - 1 / b = (b - a) / (a * b) := by
    field_simp
    <;> ring
  have hBSq : ‖b‖ ^ 2 = (3 / 2 : ℝ) ^ 2 + (t - rho.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [b, Complex.normSq_apply, hRho]
    ring
  change ‖1 / a - 1 / b‖ ≤ _
  rw [hDifference, norm_div, norm_mul]
  calc
    _ ≤ (7 / 4 : ℝ) / (‖a‖ * ‖b‖) :=
      div_le_div_of_nonneg_right hDistance (by positivity)
    _ ≤ 6 / (delta * ‖b‖ ^ 2) := by
      apply (div_le_div_iff₀ (mul_pos hANorm hBNorm) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_right hRatio hBNorm.le,
        mul_nonneg hANorm.le hBNorm.le]
    _ = _ := by rw [hBSq]; field_simp; ring

theorem logDeriv_strip_difference_le_kernel {iota : Type*} {f : ℂ → ℂ}
    (rho : iota → ℂ) (hRho : ∀ p, (rho p).re = 1 / 2)
    (hExpansion : ∃ B : ℂ, ∀ z : ℂ, f z ≠ 0 →
      HasSum (fun p => 1 / (z - rho p) + 1 / (rho p - 2)) (logDeriv f z - B))
    {sigma delta : ℝ} (hLo : 1 / 4 ≤ sigma) (hHi : sigma ≤ 2)
    (hDelta : 0 < delta) (hDeltaOne : delta ≤ 1) (t : ℝ)
    (hSeparated : ∀ p, delta ≤ |t - (rho p).im|)
    (hLeft : f ((sigma : ℂ) + (t : ℂ) * I) ≠ 0)
    (hRight : f ((2 : ℂ) + (t : ℂ) * I) ≠ 0)
    (hKernel : HasSum (fun p => (3 / 2 : ℝ) /
      ((3 / 2 : ℝ) ^ 2 + (t - (rho p).im) ^ 2))
      (logDeriv f ((2 : ℂ) + (t : ℂ) * I)).re) :
    ‖logDeriv f ((sigma : ℂ) + (t : ℂ) * I) -
      logDeriv f ((2 : ℂ) + (t : ℂ) * I)‖ ≤
        (4 / delta) * (logDeriv f ((2 : ℂ) + (t : ℂ) * I)).re := by
  obtain ⟨B, hB⟩ := hExpansion
  have hDifference := (hB ((sigma : ℂ) + (t : ℂ) * I) hLeft).sub
    (hB ((2 : ℂ) + (t : ℂ) * I) hRight)
  have hDifference' : HasSum (fun p =>
      1 / ((sigma : ℂ) + (t : ℂ) * I - rho p) -
        1 / ((2 : ℂ) + (t : ℂ) * I - rho p))
      (logDeriv f ((sigma : ℂ) + (t : ℂ) * I) -
        logDeriv f ((2 : ℂ) + (t : ℂ) * I)) := by
    convert hDifference using 1
    · funext p
      ring
    · ring
  exact hDifference'.norm_le_of_bounded (hKernel.mul_left (4 / delta))
    (fun p => reciprocal_strip_difference_le_kernel (hRho p) hLo hHi hDelta hDeltaOne t
      (hSeparated p))

theorem paperZetaCompletion_ne_zero_of_height_separated {sigma t delta : ℝ}
    (hDelta : 0 < delta)
    (hSeparated : ∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
      delta ≤ |t - (divisorZeroIndex₀_val p).im|) :
    PaperAZetaFoundation.paperZetaCompletion ((sigma : ℂ) + (t : ℂ) * I) ≠ 0 := by
  intro hZero
  obtain ⟨p, hp⟩ := PaperAZetaFoundation.paperZetaCompletion_zero_has_index hZero
  have hIm := congrArg Complex.im hp
  norm_num at hIm
  have h := hSeparated p
  rw [hIm, sub_self, abs_zero] at h
  linarith

theorem paperZetaCompletion_horizontal_difference_le
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH)
    {sigma t delta : ℝ} (hLo : 1 / 4 ≤ sigma) (hHi : sigma ≤ 2)
    (hDelta : 0 < delta) (hDeltaOne : delta ≤ 1)
    (hSeparated : ∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
      delta ≤ |t - (divisorZeroIndex₀_val p).im|) :
    ‖logDeriv PaperAZetaFoundation.paperZetaCompletion ((sigma : ℂ) + (t : ℂ) * I) -
      logDeriv PaperAZetaFoundation.paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)‖ ≤
        2 * PaperADirichletFoundation.paperUq 1 t / delta := by
  let rho : PaperAZetaFoundation.PaperZetaZeroIndex → ℂ :=
    fun p => divisorZeroIndex₀_val p + 2
  have hRho (p) : (rho p).re = 1 / 2 :=
    PaperAZetaFoundation.paperZetaCompletion_zero_re_eq_half grh
      (PaperAZetaFoundation.paperZetaCompletion_index_eq_zero p)
  obtain ⟨B, hB⟩ := PaperAZetaFoundation.paperZetaCompletion_hasSum_logDeriv
  have hExpansion : ∃ C : ℂ, ∀ z : ℂ, PaperAZetaFoundation.paperZetaCompletion z ≠ 0 →
      HasSum (fun p => 1 / (z - rho p) + 1 / (rho p - 2))
        (logDeriv PaperAZetaFoundation.paperZetaCompletion z - C) := by
    refine ⟨B, ?_⟩
    intro z hz
    simpa only [rho, add_sub_cancel_right] using hB z hz
  have hKernel : HasSum (fun p => (3 / 2 : ℝ) /
      ((3 / 2 : ℝ) ^ 2 + (t - (rho p).im) ^ 2))
      (logDeriv PaperAZetaFoundation.paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := by
    simpa [rho] using PaperAZetaFoundation.paperZetaCompletion_zeroKernel_hasSum grh t
  have h := logDeriv_strip_difference_le_kernel rho hRho hExpansion hLo hHi hDelta hDeltaOne t
    (by simpa [rho] using hSeparated)
    (paperZetaCompletion_ne_zero_of_height_separated hDelta hSeparated)
    (PaperAZetaFoundation.paperZetaCompletion_ne_zero_of_one_le_re (by norm_num)) hKernel
  calc
    _ ≤ (4 / delta) *
        (logDeriv PaperAZetaFoundation.paperZetaCompletion ((2 : ℂ) + (t : ℂ) * I)).re := h
    _ ≤ (4 / delta) * (PaperADirichletFoundation.paperUq 1 t / 2) :=
      mul_le_mul_of_nonneg_left (PaperAZetaFoundation.paperZetaCompletion_logDeriv_re_le_half_U t)
        (by positivity)
    _ = _ := by ring

theorem norm_reciprocal_le_one_of_abs_im {z : ℂ} (hz : 1 ≤ |z.im|) : ‖1 / z‖ ≤ 1 := by
  have hNorm : 1 ≤ ‖z‖ := hz.trans (Complex.abs_im_le_norm z)
  rw [one_div, norm_inv, ← one_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖z‖)).2
  simpa using hNorm

/-- An actual uniform horizontal-strip logarithmic-derivative bound.
The only zero-free information is the supplied numerical separation,
which the preceding height-selection theorem proves exists. -/
theorem exists_horizontal_zeta_logDeriv_bound
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ sigma t delta : ℝ,
      1 / 4 ≤ sigma → sigma ≤ 2 → 1 ≤ |t| → 0 < delta → delta ≤ 1 →
      (∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |t - (divisorZeroIndex₀_val p).im|) →
      ‖logDeriv riemannZeta ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        2 * PaperADirichletFoundation.paperUq 1 t / delta +
          C * Real.log (|t| + 2) + 6 := by
  obtain ⟨C, hC, hPsi⟩ := Complex.exists_norm_digamma_le_log
    (a := (1 / 8 : ℝ)) (b := (1 : ℝ)) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro sigma t delta hLo hHi hT hDelta hDeltaOne hSeparated
  let s : ℂ := (sigma : ℂ) + (t : ℂ) * I
  let s0 : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hsRe : 0 < s.re := by dsimp [s]; norm_num; linarith
  have hs1 : s ≠ 1 := by
    intro h
    have hIm := congrArg Complex.im h
    norm_num [s] at hIm
    rw [hIm, abs_zero] at hT
    norm_num at hT
  have hs01 : s0 ≠ 1 := by intro h; have hRe := congrArg Complex.re h; norm_num [s0] at hRe
  have hPhi : PaperAZetaFoundation.paperZetaCompletion s ≠ 0 :=
    paperZetaCompletion_ne_zero_of_height_separated hDelta hSeparated
  have hZeta : riemannZeta s ≠ 0 := by
    by_cases hOne : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re hOne
    · intro hZero
      exact hPhi ((PaperAZetaFoundation.paperZetaCompletion_zero_iff hsRe (lt_of_not_ge hOne)).2 hZero)
  have hZeta0 : riemannZeta s0 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by dsimp [s0]; norm_num)
  have hLeft := PaperAZetaFoundation.paperZetaCompletion_logDeriv_eq hsRe hs1 hZeta
  have hRight := PaperAZetaFoundation.paperZetaCompletion_logDeriv_eq
    (s := s0) (by dsimp [s0]; norm_num) hs01 hZeta0
  have hCancel : logDeriv riemannZeta s =
      (logDeriv PaperAZetaFoundation.paperZetaCompletion s -
        logDeriv PaperAZetaFoundation.paperZetaCompletion s0) +
      logDeriv riemannZeta s0 + (digamma (s0 / 2) - digamma (s / 2)) / 2 +
        (1 / s0 + 1 / (s0 - 1) - 1 / s - 1 / (s - 1)) := by
    rw [hLeft, hRight]
    ring
  have hDifference := paperZetaCompletion_horizontal_difference_le grh hLo hHi hDelta hDeltaOne hSeparated
  have hEuler : ‖logDeriv riemannZeta s0‖ ≤ 2 :=
    PaperAZetaFoundation.norm_riemannZeta_logDeriv_le_two (by dsimp [s0]; norm_num)
  have hPsiBound {w : ℂ} (hReLo : 1 / 4 ≤ w.re) (hReHi : w.re ≤ 2) (hIm : w.im = t) :
      ‖digamma (w / 2)‖ ≤ C * Real.log (|t| + 2) := by
    have hReal : (w / 2).re = w.re / 2 := by simp
    have hImag : (w / 2).im = w.im / 2 := by simp
    have h := hPsi (w / 2) (by rw [hReal]; linarith) (by rw [hReal]; linarith)
    calc
      _ ≤ C * Real.log (|(w / 2).im| + 2) := h
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.log_le_log (by positivity)
        rw [hImag, hIm, abs_div]
        norm_num
  have hPsiS : ‖digamma (s / 2)‖ ≤ C * Real.log (|t| + 2) :=
    hPsiBound (by dsimp [s]; simpa using hLo) (by dsimp [s]; simpa using hHi) (by simp [s])
  have hPsiS0 : ‖digamma (s0 / 2)‖ ≤ C * Real.log (|t| + 2) :=
    hPsiBound (by dsimp [s0]; norm_num) (by dsimp [s0]; norm_num) (by simp [s0])
  have hPsiDiff : ‖(digamma (s0 / 2) - digamma (s / 2)) / 2‖ ≤ C * Real.log (|t| + 2) := by
    rw [norm_div]
    norm_num
    have h := norm_sub_le (digamma (s0 / 2)) (digamma (s / 2))
    linarith
  have hRat : ‖1 / s0 + 1 / (s0 - 1) - 1 / s - 1 / (s - 1)‖ ≤ 4 := by
    have h1 := norm_reciprocal_le_one_of_abs_im (z := s0) (by simpa [s0] using hT)
    have h2 := norm_reciprocal_le_one_of_abs_im (z := s0 - 1) (by simpa [s0] using hT)
    have h3 := norm_reciprocal_le_one_of_abs_im (z := s) (by simpa [s] using hT)
    have h4 := norm_reciprocal_le_one_of_abs_im (z := s - 1) (by simpa [s] using hT)
    calc
      _ ≤ (‖1 / s0‖ + ‖1 / (s0 - 1)‖) + ‖1 / s‖ + ‖1 / (s - 1)‖ :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ 4 := by linarith
  change ‖logDeriv riemannZeta s‖ ≤ _
  rw [hCancel]
  calc
    _ ≤ (‖logDeriv PaperAZetaFoundation.paperZetaCompletion s -
        logDeriv PaperAZetaFoundation.paperZetaCompletion s0‖ + ‖logDeriv riemannZeta s0‖) +
        ‖(digamma (s0 / 2) - digamma (s / 2)) / 2‖ +
          ‖1 / s0 + 1 / (s0 - 1) - 1 / s - 1 / (s - 1)‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by dsimp [s, s0] at *; linarith

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.reciprocal_strip_difference_le_kernel
#print axioms GoldbachAudit.PaperA.reciprocal_strip_difference_le_kernel
#check GoldbachAudit.PaperA.logDeriv_strip_difference_le_kernel
#print axioms GoldbachAudit.PaperA.logDeriv_strip_difference_le_kernel
#check GoldbachAudit.PaperA.paperZetaCompletion_horizontal_difference_le
#print axioms GoldbachAudit.PaperA.paperZetaCompletion_horizontal_difference_le
#check GoldbachAudit.PaperA.exists_horizontal_zeta_logDeriv_bound
#print axioms GoldbachAudit.PaperA.exists_horizontal_zeta_logDeriv_bound
