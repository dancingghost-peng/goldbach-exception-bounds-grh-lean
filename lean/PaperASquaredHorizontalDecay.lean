import PaperAHorizontalLogDeriv
import PaperAZetaHorizontalHeights
import PaperASquaredMellinInversion
import PaperASquaredContour

/-!
Uniform horizontal-edge bounds for the genuine squared-weight Mellin
integrand.  The constants on horizontal edges need not be the explicit
vertical-line constants, since these edges tend to zero.
-/

noncomputable section

open Complex Complex.Hadamard MeasureTheory Set Filter
open scoped Topology

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem norm_squaredMellinNumerator_strip_le {s : ℂ} (hLo : 0 ≤ s.re) (hHi : s.re ≤ 2) :
    ‖paperSquaredMellinNumerator s‖ ≤ 73 := by
  have hRise := norm_squaredMellin_rising_density_le_one hLo
  have hFirst := norm_squaredMellin_first_atom_le_two hLo
  have hFall : ‖(2 : ℂ) * (∫ u in (2 : ℝ)..3, (u : ℂ) ^ (s + 1))‖ ≤ 54 := by
    have hInt : ‖∫ u in (2 : ℝ)..3, (u : ℂ) ^ (s + 1)‖ ≤ 27 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (2 : ℝ)) (b := (3 : ℝ)) (C := (27 : ℝ))
        (f := fun u : ℝ => (u : ℂ) ^ (s + 1)) (fun u hu => ?_)
      · norm_num at h
        exact h
      · rw [uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        calc
          u ^ (s + 1).re ≤ u ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hu.1])
              (by simp only [add_re, one_re]; linarith)
          _ = u ^ (3 : ℕ) := Real.rpow_natCast _ _
          _ ≤ (3 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hu0.le hu.2 3
          _ = 27 := by norm_num
    rw [norm_mul]
    norm_num
    linarith
  have hSecond : ‖(2 : ℂ) * (2 : ℂ) ^ (s + 1)‖ ≤ 16 := by
    have hPow : ‖(2 : ℂ) ^ (s + 1)‖ ≤ 8 := by
      have hNorm := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (s + 1)
      norm_num only [Complex.ofReal_ofNat] at hNorm
      rw [hNorm]
      calc
        (2 : ℝ) ^ (s + 1).re ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by simp only [add_re, one_re]; linarith)
        _ = 8 := by norm_num
    rw [norm_mul]
    norm_num
    linarith
  unfold paperSquaredMellinNumerator
  have hNorm := (norm_sub_le
    ((32 : ℂ) * (∫ u in (0 : ℝ)..(1 / 4 : ℝ), (u : ℂ) ^ (s + 1)) +
      (2 : ℂ) * (∫ u in (2 : ℝ)..3, (u : ℂ) ^ (s + 1)) -
        8 * (1 / 4 : ℂ) ^ (s + 1)) (2 * (2 : ℂ) ^ (s + 1))).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  linarith

theorem norm_paperSquaredMellin_horizontal_le {sigma t : ℝ}
    (hLo : 1 / 4 ≤ sigma) (hHi : sigma ≤ 2) (hT : 0 < |t|) :
    ‖paperSquaredMellin ((sigma : ℂ) + (t : ℂ) * I)‖ ≤ 73 / t ^ 2 := by
  let s : ℂ := (sigma : ℂ) + (t : ℂ) * I
  have ht0 : t ≠ 0 := by intro h; simp [h] at hT
  have hDen : t ^ 2 ≤ ‖s * (s + 1)‖ := by
    have h1 : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
    have h2 : |t| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
    rw [norm_mul]
    simpa only [← pow_two, sq_abs] using mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg s)
  change ‖paperSquaredMellin s‖ ≤ _
  rw [paperSquaredMellin_eq_numerator (by dsimp [s]; norm_num; linarith), norm_div]
  exact (div_le_div_of_nonneg_right
    (norm_squaredMellinNumerator_strip_le (by dsimp [s]; norm_num; linarith)
      (by dsimp [s]; simpa using hHi)) (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_ne_zero ht0) hDen)

theorem horizontal_log_budget_le_linear {t C : ℝ} (hT : 4 ≤ t) (hC : 0 ≤ C) :
    32 * PaperADirichletFoundation.paperUq 1 t ^ 2 + C * Real.log (|t| + 2) + 6 ≤
      (4614 + 2 * C) * t := by
  have ht0 : 0 ≤ t := by linarith
  have hS := Real.sqrt_nonneg t
  have hS2 := Real.sq_sqrt ht0
  have hSOne : 1 ≤ Real.sqrt t := by nlinarith
  have hSLarge : Real.sqrt (4 + t) ≤ 2 * Real.sqrt t := by
    have hA := Real.sqrt_nonneg (4 + t)
    have hA2 := Real.sq_sqrt (by linarith : 0 ≤ 4 + t)
    nlinarith
  have hU : PaperADirichletFoundation.paperUq 1 t ≤ 12 * Real.sqrt t := by
    simp only [PaperADirichletFoundation.paperUq, Nat.cast_one, one_mul, abs_of_nonneg ht0]
    have hLog := PaperADirichletFoundation.real_log_le_sqrt (by linarith : 0 < 4 + t)
    linarith
  have hUSq : PaperADirichletFoundation.paperUq 1 t ^ 2 ≤ 144 * t := by
    have h := (sq_le_sq₀ (by linarith [PaperADirichletFoundation.paperUq_ge_ten 1 t])
      (by positivity : 0 ≤ 12 * Real.sqrt t)).2 hU
    nlinarith
  have hLog : Real.log (|t| + 2) ≤ 2 * t := by
    rw [abs_of_nonneg ht0]
    have hA := Real.sqrt_nonneg (t + 2)
    have hA2 := Real.sq_sqrt (by linarith : 0 ≤ t + 2)
    have hLog := PaperADirichletFoundation.real_log_le_sqrt (by linarith : 0 < t + 2)
    have hBound : Real.sqrt (t + 2) ≤ 2 * t := by nlinarith
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hLog hC]

def squaredHorizontalEdge (X t : ℝ) : ℂ :=
  ∫ sigma in (1 / 4 : ℝ)..2,
    squaredContourIntegrand X ((sigma : ℂ) + (t : ℂ) * I)

def squaredHorizontalBudget (X C : ℝ) : ℝ :=
  (7 / 4 : ℝ) * 73 * X ^ 2 * (4614 + 2 * C)

theorem exists_squaredHorizontalEdge_bound
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X t delta : ℝ, 1 ≤ X → 4 ≤ |t| → 0 < delta → delta ≤ 1 →
      1 / delta ≤ 16 * PaperADirichletFoundation.paperUq 1 t →
      (∀ p : PaperAZetaFoundation.PaperZetaZeroIndex,
        delta ≤ |t - (divisorZeroIndex₀_val p).im|) →
      ‖squaredHorizontalEdge X t‖ ≤ squaredHorizontalBudget X C / |t| := by
  obtain ⟨C, hC, hLog⟩ := exists_horizontal_zeta_logDeriv_bound grh
  refine ⟨C, hC, ?_⟩
  intro X t delta hX hT hDelta hDeltaOne hReciprocal hSeparated
  have ht0 : 0 < |t| := by linarith
  have htne : t ≠ 0 := by intro h; simp [h] at ht0
  have hU : 0 ≤ PaperADirichletFoundation.paperUq 1 t := by
    linarith [PaperADirichletFoundation.paperUq_ge_ten 1 t]
  have hLogCost : 2 * PaperADirichletFoundation.paperUq 1 t / delta ≤
      32 * PaperADirichletFoundation.paperUq 1 t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hReciprocal (show 0 ≤ 2 * PaperADirichletFoundation.paperUq 1 t by positivity)
    convert h using 1 <;> ring
  have hBudget : 32 * PaperADirichletFoundation.paperUq 1 t ^ 2 + C * Real.log (|t| + 2) + 6 ≤
      (4614 + 2 * C) * |t| := by
    have h := horizontal_log_budget_le_linear (t := |t|) hT hC.le
    simpa only [PaperADirichletFoundation.paperUq, abs_abs] using h
  have hPoint (sigma : ℝ) (hLo : 1 / 4 ≤ sigma) (hHi : sigma ≤ 2) :
      ‖squaredContourIntegrand X ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        73 * X ^ 2 * (4614 + 2 * C) / |t| := by
    have hLogPoint := hLog sigma t delta hLo hHi (by linarith) hDelta hDeltaOne hSeparated
    have hLogLinear : ‖logDeriv riemannZeta ((sigma : ℂ) + (t : ℂ) * I)‖ ≤
        (4614 + 2 * C) * |t| := by linarith
    have hPower : ‖(X : ℂ) ^ ((sigma : ℂ) + (t : ℂ) * I)‖ ≤ X ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < X)]
      norm_num
      have h := Real.rpow_le_rpow_of_exponent_le hX hHi
      simpa only [Real.rpow_two] using h
    have hMellin := norm_paperSquaredMellin_horizontal_le hLo hHi ht0
    unfold squaredContourIntegrand scaledSquaredMellin
    rw [norm_mul, norm_neg, norm_mul]
    calc
      _ ≤ ((4614 + 2 * C) * |t|) * (X ^ 2 * (73 / t ^ 2)) :=
        mul_le_mul hLogLinear
          (mul_le_mul hPower hMellin (norm_nonneg _) (sq_nonneg X))
          (by positivity) (by positivity)
      _ = _ := by
        rw [← sq_abs t]
        field_simp
        <;> ring
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1 / 4 : ℝ)) (b := (2 : ℝ))
    (C := 73 * X ^ 2 * (4614 + 2 * C) / |t|)
    (f := fun sigma : ℝ => squaredContourIntegrand X ((sigma : ℂ) + (t : ℂ) * I)) (fun sigma hSigma => by
      rw [uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 2)] at hSigma
      exact hPoint sigma hSigma.1.le hSigma.2)
  change ‖squaredHorizontalEdge X t‖ ≤ _
  unfold squaredHorizontalEdge
  convert hInt using 1
  norm_num [squaredHorizontalBudget]
  ring

theorem squaredHorizontalBudget_div_tendsto_zero (X C : ℝ) :
    Tendsto (fun t : ℝ => squaredHorizontalBudget X C / t) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using
    (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
      Tendsto (fun t : ℝ => squaredHorizontalBudget X C * t⁻¹) atTop
        (𝓝 (squaredHorizontalBudget X C * 0)))

/-- Actual symmetric contours tending to infinity, with both horizontal
edges vanishing for every manuscript scale X >= 1. -/
theorem exists_squaredHorizontalEdges_tendsto_zero
    (grh : PaperADirichletFoundation.PrimitiveDirichletGRH) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n : ℕ, (n : ℝ) + 4 < T n) ∧
      (∀ n rho, PaperAZetaFoundation.paperZetaCompletion rho = 0 → |rho.im| ≠ T n) ∧
      ∀ X : ℝ, 1 ≤ X →
        Tendsto (fun n => squaredHorizontalEdge X (T n)) atTop (𝓝 0) ∧
          Tendsto (fun n => squaredHorizontalEdge X (-T n)) atTop (𝓝 0) := by
  classical
  have hSelections (n : ℕ) := exists_symmetric_zeta_separated_height grh ((n : ℝ) + 4)
  choose T hT delta hDelta hDeltaOne hReciprocal hSeparated hNegative using hSelections
  have hLower (n : ℕ) : (n : ℝ) + 4 < T n := (hT n).1
  have hFour (n : ℕ) : 4 ≤ T n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith [hLower n]
  have hTendsto : Tendsto T atTop atTop := by
    apply tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ T n by linarith [hLower n])
    exact tendsto_natCast_atTop_atTop
  refine ⟨T, hTendsto, hLower, ?_, ?_⟩
  · intro n rho hZero hHeight
    obtain ⟨p, hp⟩ := PaperAZetaFoundation.paperZetaCompletion_zero_has_index hZero
    have hIm := congrArg Complex.im hp
    norm_num at hIm
    have hAbs : rho.im = T n ∨ rho.im = -T n := (abs_eq (by linarith [hFour n])).mp hHeight
    rcases hAbs with hPos | hNeg
    · have h := hSeparated n p
      rw [hIm, hPos, sub_self, abs_zero] at h
      linarith [hDelta n]
    · have h := hNegative n p
      rw [hIm, hNeg, sub_self, abs_zero] at h
      linarith [hDelta n]
  · intro X hX
    obtain ⟨C, hC, hBound⟩ := exists_squaredHorizontalEdge_bound grh
    have hBudgetTendsto := (squaredHorizontalBudget_div_tendsto_zero X C).comp hTendsto
    constructor
    · apply squeeze_zero_norm _ hBudgetTendsto
      intro n
      have h := hBound X (T n) (delta n) hX (by simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using hFour n)
        (hDelta n) (hDeltaOne n) (hReciprocal n) (hSeparated n)
      simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using h
    · apply squeeze_zero_norm _ hBudgetTendsto
      intro n
      have hRecip : 1 / delta n ≤ 16 * PaperADirichletFoundation.paperUq 1 (-T n) := by
        simpa [PaperADirichletFoundation.paperUq, abs_neg] using hReciprocal n
      have h := hBound X (-T n) (delta n) hX (by simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using hFour n)
        (hDelta n) (hDeltaOne n) hRecip (hNegative n)
      simpa [abs_of_nonneg (by linarith [hFour n] : 0 ≤ T n)] using h

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.norm_paperSquaredMellin_horizontal_le
#print axioms GoldbachAudit.PaperA.norm_paperSquaredMellin_horizontal_le
#check GoldbachAudit.PaperA.horizontal_log_budget_le_linear
#print axioms GoldbachAudit.PaperA.horizontal_log_budget_le_linear
#check GoldbachAudit.PaperA.exists_squaredHorizontalEdges_tendsto_zero
#print axioms GoldbachAudit.PaperA.exists_squaredHorizontalEdges_tendsto_zero
