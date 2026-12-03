import GoldbachAudit.PaperAFourier
import GoldbachAudit.PaperAPrimeSum
import PaperASquaredPerron
import PaperAArcIntegrals

/-! Exact discrete energy and the squared-weight Perron interface for S_X. -/

noncomputable section

open MeasureTheory Finset
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperFourierCoeff_finitePrimeSum_at (s : Finset ℕ) (c : ℕ → ℂ)
    {i : ℕ} (hi : i ∈ s) : fourierCoeff (finitePrimeSum s c) (i : ℤ) = c i := by
  change fourierCoeff (fun x => ∑ j ∈ s, c j * fourier (j : ℤ) x) (i : ℤ) = _
  rw [fourierCoeff_finiteSum]
  simp [hi]

theorem paperFourierCoeff_finitePrimeSum_outside (s : Finset ℕ) (c : ℕ → ℂ)
    {n : ℤ} (hn : n ∉ s.image (fun j : ℕ => (j : ℤ))) :
    fourierCoeff (finitePrimeSum s c) n = 0 := by
  change fourierCoeff (fun x => ∑ j ∈ s, c j * fourier (j : ℤ) x) n = _
  rw [fourierCoeff_finiteSum]
  apply sum_eq_zero
  intro j hj
  have hne : (j : ℤ) ≠ n := fun he => hn (mem_image.mpr ⟨j, hj, he⟩)
  simp [hne]

/-- Parseval for the actual functions before passing to an almost-everywhere quotient. -/
theorem paperParseval_actual (f : AddCircle (1 : ℝ) → ℂ)
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 := by
  have hp := tsum_sq_fourierCoeff (hf.toLp f)
  simp only [fourierCoeff_memLp_toLp] at hp
  rw [hp]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem paperFinitePrimeSum_square_integral (s : Finset ℕ) (c : ℕ → ℂ) :
    (∫ x : AddCircle (1 : ℝ), ‖finitePrimeSum s c x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hf : MemLp (finitePrimeSum s c) 2 AddCircle.haarAddCircle :=
    (finitePrimeSum_continuous s c).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [paperParseval_actual _ hf]
  calc
    _ = ∑ n ∈ s.image (fun j : ℕ => (j : ℤ)), ‖fourierCoeff (finitePrimeSum s c) n‖ ^ 2 := by
      apply tsum_eq_sum
      intro n hn
      rw [paperFourierCoeff_finitePrimeSum_outside s c hn]
      simp
    _ = ∑ j ∈ s, ‖fourierCoeff (finitePrimeSum s c) (j : ℤ)‖ ^ 2 :=
      sum_image (fun _ _ _ _ h => Int.natCast_inj.mp h)
    _ = _ := sum_congr rfl (fun j hj => by rw [paperFourierCoeff_finitePrimeSum_at s c hj])

/-- Exact energy of the manuscript's actual von Mangoldt exponential sum. -/
theorem paperMangoldtSum_square_integral (X : ℝ) :
    (∫ x : AddCircle (1 : ℝ), ‖mangoldtSum X x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ n ∈ range (⌊3 * X⌋₊ + 1), mangoldtWeight X n ^ 2 := by
  unfold mangoldtSum
  rw [paperFinitePrimeSum_square_integral]
  apply sum_congr rfl
  intro n hn
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

def paperSquaredMangoldtMass (X : ℝ) : ℝ :=
  ∑ n ∈ range (⌊3 * X⌋₊ + 1),
    ArithmeticFunction.vonMangoldt n * paperWeight ((n : ℝ) / X) ^ 2

theorem paperSquaredMangoldtMass_nonneg (X : ℝ) : 0 ≤ paperSquaredMangoldtMass X :=
  sum_nonneg (fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))

theorem paperMangoldtSum_energy_le_log_mass {X : ℝ} (hX : 1 ≤ X) :
    (∫ x : AddCircle (1 : ℝ), ‖mangoldtSum X x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      Real.log (3 * X) * paperSquaredMangoldtMass X := by
  rw [paperMangoldtSum_square_integral, paperSquaredMangoldtMass, mul_sum]
  apply sum_le_sum
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0, mangoldtWeight]
  · have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hnmax : (n : ℝ) ≤ 3 * X := by
      have hnNat : n ≤ ⌊3 * X⌋₊ := by have := mem_range.mp hn; omega
      exact (Nat.cast_le.mpr hnNat).trans (Nat.floor_le (by linarith))
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log (3 * X) :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnPos hnmax)
    have hsq := mul_le_mul_of_nonneg_right hΛ (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    have hw := mul_le_mul_of_nonneg_right hsq (sq_nonneg (paperWeight ((n : ℝ) / X)))
    dsimp [mangoldtWeight]
    nlinarith only [hw]

/-- The finite real mass is exactly the weighted Dirichlet series used by Perron. -/
theorem paperSquaredMangoldtMass_eq_tsum {X : ℝ} (hX : 0 < X) :
    (paperSquaredMangoldtMass X : ℂ) =
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * paperSquaredWeight ((n : ℝ) / X) := by
  symm
  calc
    _ = ∑ n ∈ range (⌊3 * X⌋₊ + 1),
        (ArithmeticFunction.vonMangoldt n : ℂ) * paperSquaredWeight ((n : ℝ) / X) := by
      apply tsum_eq_sum
      intro n hn
      have hfloor : ⌊3 * X⌋₊ < n := by simp only [mem_range] at hn; omega
      have hnR : 3 * X < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hfloor
      have harg : 3 ≤ (n : ℝ) / X := (le_div_iff₀ hX).mpr hnR.le
      simp [paperSquaredWeight, paperWeight_zero_right harg]
    _ = _ := by
      unfold paperSquaredMangoldtMass
      change _ = Complex.ofRealHom (∑ n ∈ range (⌊3 * X⌋₊ + 1),
        ArithmeticFunction.vonMangoldt n * paperWeight ((n : ℝ) / X) ^ 2)
      rw [map_sum Complex.ofRealHom]
      apply sum_congr rfl
      intro n hn
      change (ArithmeticFunction.vonMangoldt n : ℂ) * (paperWeight ((n : ℝ) / X) : ℂ) ^ 2 =
        ((ArithmeticFunction.vonMangoldt n * paperWeight ((n : ℝ) / X) ^ 2 : ℝ) : ℂ)
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]

/-- This supplies the exact actual-mass interface to the proved Perron identity. -/
theorem paperSquaredMangoldtMass_eq_perron {X : ℝ} (hX : 0 < X) :
    (paperSquaredMangoldtMass X : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) *
            paperSquaredMellin ((2 : ℂ) + (t : ℂ) * Complex.I) := by
  rw [paperSquaredMangoldtMass_eq_tsum hX]
  exact (paperSquaredWeight_perron hX).tsum_eq

/-- A mass error of X/3000 above 13X/6 suffices for the original S-energy budget. -/
theorem paperMangoldtSum_energy_budget_of_mass {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (hmass : paperSquaredMangoldtMass X ≤ (2167 / 1000 : ℝ) * X) :
    (∫ x : AddCircle (1 : ℝ), ‖mangoldtSum X x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (89 / 40 : ℝ) * (X * Real.log X) := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlog3 : Real.log 3 ≤ (11 / 10 : ℝ) := by linarith [Real.log_three_lt_d9]
  have hlog := paperScale_log_ge_42 hX
  calc
    _ ≤ Real.log (3 * X) * paperSquaredMangoldtMass X := paperMangoldtSum_energy_le_log_mass hX1
    _ ≤ Real.log (3 * X) * ((2167 / 1000 : ℝ) * X) :=
      mul_le_mul_of_nonneg_left hmass (Real.log_nonneg (by linarith))
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hX0.ne']
      have hscaled := mul_le_mul_of_nonneg_left hlog hX0.le
      have hscaled3 := mul_le_mul_of_nonneg_left hlog3 hX0.le
      nlinarith only [hscaled, hscaled3, hX0]

theorem paperSquaredMangoldtMass_error_scalar_budget {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X) :
    240 * Real.sqrt X + 3000 * X ^ (1 / 4 : ℝ) ≤ X / 3000 := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hquarter : X ^ (1 / 4 : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hroot : (9720000 : ℝ) ≤ Real.sqrt X := by
    apply (Real.le_sqrt (by norm_num) hX0).mpr
    norm_num
    linarith
  have hprod := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg X)
  have hsq := Real.sq_sqrt hX0
  nlinarith only [hquarter, hprod, hsq]

/-- The paper's explicit square-weight error supplies the actual energy budget. -/
theorem paperMangoldtSum_energy_budget_of_explicit_error {X : ℝ}
    (hX : (2 * 10 ^ 18 : ℝ) ≤ X)
    (herr : |paperSquaredMangoldtMass X - 13 * X / 6| ≤
      240 * Real.sqrt X + 3000 * X ^ (1 / 4 : ℝ)) :
    (∫ x : AddCircle (1 : ℝ), ‖mangoldtSum X x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (89 / 40 : ℝ) * (X * Real.log X) := by
  apply paperMangoldtSum_energy_budget_of_mass hX
  have hupper := (abs_le.mp herr).2
  have hscalar := paperSquaredMangoldtMass_error_scalar_budget hX
  linarith

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperMangoldtSum_square_integral
#print axioms GoldbachAudit.PaperA.paperMangoldtSum_energy_le_log_mass
#print axioms GoldbachAudit.PaperA.paperSquaredMangoldtMass_eq_perron
#print axioms GoldbachAudit.PaperA.paperMangoldtSum_energy_budget_of_mass
#print axioms GoldbachAudit.PaperA.paperMangoldtSum_energy_budget_of_explicit_error
