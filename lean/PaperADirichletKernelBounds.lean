import PaperADirichletGammaLog
import PaperADirichletEulerBound
import PaperADirichletLogDerivDifference
import PaperADigammaBound

/-!
The two explicit analytic estimates for the genuine nonprincipal primitive
Dirichlet completion: the positive zero kernel and the quarter-line
logarithmic derivative. All zero-sum, Euler and Gamma inputs are proved.
-/

noncomputable section

open Complex Complex.Hadamard

set_option autoImplicit false

namespace PaperADirichletFoundation

def paperUq (q : ℕ) (t : ℝ) : ℝ :=
  10 + Real.log ((q : ℝ) * (4 + |t|))

theorem paperUq_ge_ten (q : ℕ) [NeZero q] (t : ℝ) : 10 ≤ paperUq q t := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hProduct : (1 : ℝ) ≤ (q : ℝ) * (4 + |t|) := by
    nlinarith [abs_nonneg t]
  exact le_add_of_nonneg_right (Real.log_nonneg hProduct)

theorem paperUq_eq_log_sum (q : ℕ) [NeZero q] (t : ℝ) :
    paperUq q t = 10 + Real.log (q : ℝ) + Real.log (4 + |t|) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have ht : (4 + |t| : ℝ) ≠ 0 := by positivity
  rw [paperUq, Real.log_mul hq ht]
  ring

theorem completedParity_nat {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∃ k : ℕ, (k = 0 ∨ k = 1) ∧ completedParity χ = (k : ℂ) := by
  classical
  unfold completedParity
  split_ifs
  · exact ⟨0, Or.inl rfl, by norm_num⟩
  · exact ⟨1, Or.inr rfl, by norm_num⟩

/-- The explicit real-part bound at the Euler-series point Re s=2. -/
theorem paperCompletedL_logDeriv_re_le_half_Uq {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    (logDeriv (paperCompletedL χ) ((2 : ℂ) + (t : ℂ) * I)).re ≤ paperUq q t / 2 := by
  have hL : DirichletCharacter.LFunction χ ((2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro hz
    exact paperCompletedL_ne_zero_of_one_lt_re χ (by simp)
      ((paperCompletedL_zero_iff χ (by simp)).2 hz)
  have hExpansion := paperCompletedL_logDeriv_eq hχ (by simp) hL
  have hReal := congrArg Complex.re hExpansion
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re] at hReal
  have hEuler : (logDeriv (DirichletCharacter.LFunction χ)
      ((2 : ℂ) + (t : ℂ) * I)).re ≤ 2 :=
    (Complex.re_le_norm _).trans (norm_LFunction_logDeriv_le_two χ (by simp))
  obtain ⟨k, hk, hK⟩ := completedParity_nat χ
  have hArg : (((2 : ℂ) + (t : ℂ) * I + completedParity χ) / 2) =
      (((2 + k : ℂ) + (t : ℂ) * I) / 2) := by rw [hK]; ring
  have hPsi : (digamma (((2 : ℂ) + (t : ℂ) * I + completedParity χ) / 2)).re ≤
      2 + Real.log (4 + |t|) := by
    rw [hArg]
    exact PaperADigammaBound.digamma_parity_bound k hk t
  have hPi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  rw [paperUq_eq_log_sum]
  linarith

/-- A horizontal shift of seven eighths controls the Gamma terms by eight. -/
theorem norm_digamma_parity_quarter_difference_le_eight {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖digamma ((((2 : ℂ) + (t : ℂ) * I) + completedParity χ) / 2) -
      digamma ((((1 / 4 : ℂ) + (t : ℂ) * I) + completedParity χ) / 2)‖ ≤ 8 := by
  let z : ℂ := (((1 / 4 : ℂ) + (t : ℂ) * I) + completedParity χ) / 2
  have hz : 1 / 8 ≤ z.re := by
    dsimp [z]
    simp only [Complex.div_ofNat_re, Complex.add_re]
    norm_num
    linarith [completedParity_re_nonneg χ]
  have hArg : ((((2 : ℂ) + (t : ℂ) * I) + completedParity χ) / 2) =
      z + (7 / 8 : ℂ) := by dsimp [z]; ring
  change ‖digamma _ - digamma z‖ ≤ 8
  rw [hArg]
  have h := PaperADigammaBound.norm_digamma_add_seven_eighths_sub_le hz
  have hInv : 1 / z.re ≤ 8 :=
    (div_le_iff₀ (by linarith : 0 < z.re)).2 (by linarith)
  exact h.trans hInv

/-- The original quarter-line logarithmic-derivative budget for the genuine
L-function. Its analytic input is exactly primitive Dirichlet GRH. -/
theorem norm_LFunction_logDeriv_quarter_le_five_Uq {q : ℕ} [NeZero q]
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    ‖logDeriv (DirichletCharacter.LFunction χ) ((1 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      5 * paperUq q t := by
  let sLeft : ℂ := (1 / 4 : ℂ) + (t : ℂ) * I
  let sRight : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hLeftRe : 0 < sLeft.re := by dsimp [sLeft]; norm_num
  have hRightRe : 0 < sRight.re := by dsimp [sRight]; norm_num
  have hCompletedLeft : paperCompletedL χ sLeft ≠ 0 := by
    intro hz
    have hRe := paperCompletedL_zero_re_eq_half grh hχ hPrimitive hz
    norm_num [sLeft] at hRe
  have hLLeft : DirichletCharacter.LFunction χ sLeft ≠ 0 := by
    intro hz
    exact hCompletedLeft ((paperCompletedL_zero_iff χ hLeftRe).2 hz)
  have hLRight : DirichletCharacter.LFunction χ sRight ≠ 0 := by
    intro hz
    exact paperCompletedL_ne_zero_of_one_lt_re χ (by dsimp [sRight]; norm_num)
      ((paperCompletedL_zero_iff χ hRightRe).2 hz)
  have hLeftExpansion := paperCompletedL_logDeriv_eq hχ hLeftRe hLLeft
  have hRightExpansion := paperCompletedL_logDeriv_eq hχ hRightRe hLRight
  have hCancel : logDeriv (DirichletCharacter.LFunction χ) sLeft =
      (logDeriv (paperCompletedL χ) sLeft - logDeriv (paperCompletedL χ) sRight) +
        logDeriv (DirichletCharacter.LFunction χ) sRight +
          (digamma ((sRight + completedParity χ) / 2) -
            digamma ((sLeft + completedParity χ) / 2)) / 2 := by
    rw [hLeftExpansion, hRightExpansion]
    ring
  have hCompletionDiff :
      ‖logDeriv (paperCompletedL χ) sLeft - logDeriv (paperCompletedL χ) sRight‖ ≤
        7 * (paperUq q t / 2) :=
    (paperCompletedL_logDeriv_difference_le_seven grh hχ hPrimitive t).trans
      (mul_le_mul_of_nonneg_left (paperCompletedL_logDeriv_re_le_half_Uq hχ t)
        (by norm_num))
  have hEuler : ‖logDeriv (DirichletCharacter.LFunction χ) sRight‖ ≤ 2 :=
    norm_LFunction_logDeriv_le_two χ (by dsimp [sRight]; norm_num)
  have hPsi : ‖(digamma ((sRight + completedParity χ) / 2) -
      digamma ((sLeft + completedParity χ) / 2)) / 2‖ ≤ 4 := by
    have h := norm_digamma_parity_quarter_difference_le_eight χ t
    rw [norm_div]
    norm_num
    dsimp [sRight, sLeft]
    linarith
  change ‖logDeriv (DirichletCharacter.LFunction χ) sLeft‖ ≤ _
  rw [hCancel]
  calc
    _ ≤ (‖logDeriv (paperCompletedL χ) sLeft - logDeriv (paperCompletedL χ) sRight‖ +
        ‖logDeriv (DirichletCharacter.LFunction χ) sRight‖) +
        ‖(digamma ((sRight + completedParity χ) / 2) -
          digamma ((sLeft + completedParity χ) / 2)) / 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (7 * (paperUq q t / 2) + 2) + 4 :=
      add_le_add (add_le_add hCompletionDiff hEuler) hPsi
    _ ≤ 5 * paperUq q t := by linarith [paperUq_ge_ten q t]

/-- The multiplicity-indexed positive kernel itself satisfies the original
U/2 budget. There is no extra zero-sum assumption in this theorem. -/
theorem paperCompletedL_zeroKernel_le_half_Uq {q : ℕ} [NeZero q]
    (grh : PrimitiveDirichletGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hPrimitive : χ.IsPrimitive) (t : ℝ) :
    (∑' p : divisorZeroIndex₀ (fun w : ℂ => paperCompletedL χ (w + 2)) Set.univ,
      (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + (t - (divisorZeroIndex₀_val p).im) ^ 2)) ≤
      paperUq q t / 2 := by
  rw [(paperCompletedL_zeroKernel_hasSum grh hχ hPrimitive t).tsum_eq]
  exact paperCompletedL_logDeriv_re_le_half_Uq hχ t

end PaperADirichletFoundation

#check PaperADirichletFoundation.paperCompletedL_logDeriv_re_le_half_Uq
#print axioms PaperADirichletFoundation.paperCompletedL_logDeriv_re_le_half_Uq
#check PaperADirichletFoundation.norm_LFunction_logDeriv_quarter_le_five_Uq
#print axioms PaperADirichletFoundation.norm_LFunction_logDeriv_quarter_le_five_Uq
#check PaperADirichletFoundation.paperCompletedL_zeroKernel_le_half_Uq
#print axioms PaperADirichletFoundation.paperCompletedL_zeroKernel_le_half_Uq
