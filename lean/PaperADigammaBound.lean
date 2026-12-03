import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
An explicit upper bound for the real part of the digamma function in the right
half-plane.  The constants are numerical, rather than existential growth constants.
The last theorem is the gamma-factor bound needed by Paper A's zero kernel.
-/

namespace PaperADigammaBound

open Complex Finset Filter Topology

/-- A sharper majorant for the digamma summand when `1 ≤ re z`. -/
theorem norm_digamma_summand_le {z : ℂ} (hz : 1 ≤ z.re) (n : ℕ) :
    ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖ ≤
      ‖z - 1‖ / ((n : ℝ) + 1) ^ 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < (z + n).re := by simp only [add_re, natCast_re]; linarith
  have hne : z + n ≠ 0 := fun h => by simp [h] at hpos
  have hnorm : (n : ℝ) + 1 ≤ ‖z + n‖ := by
    have h := re_le_norm (z + n)
    simp only [add_re, natCast_re] at h
    linarith
  rw [Complex.inv_add_one_sub_inv_eq hne, norm_mul, norm_inv, norm_mul,
    Complex.norm_natCast_add_one, ← div_eq_mul_inv]
  calc
    ‖z - 1‖ / (((n : ℝ) + 1) * ‖z + n‖) ≤
        ‖z - 1‖ / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by gcongr
    _ = ‖z - 1‖ / ((n : ℝ) + 1) ^ 2 := by ring

/-- The real part of a summand is bounded by its positive harmonic term. -/
theorem re_digamma_summand_le {z : ℂ} (hz : 1 ≤ z.re) (n : ℕ) :
    (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹).re ≤ ((n : ℝ) + 1)⁻¹ := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 ≤ (z + n).re := by simp only [add_re, natCast_re]; linarith
  have hinv : 0 ≤ ((z + n)⁻¹).re := by
    rw [inv_re]
    exact div_nonneg hpos (normSq_nonneg _)
  have hreal : (((n : ℂ) + 1)⁻¹).re = ((n : ℝ) + 1)⁻¹ := by
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [sub_re, hreal]
  linarith

set_option maxHeartbeats 1000000 in
/-- Explicit digamma real-part bound on the whole closed half-plane `re z ≥ 1`. -/
theorem digamma_re_le {z : ℂ} (hz : 1 ≤ z.re) :
    (digamma z).re ≤ 2 + Real.log (2 + ‖z - 1‖) := by
  have hsum := Complex.hasSum_digamma_of_re_pos (z₀ := z) (by linarith : 0 < z.re)
  set M : ℕ := ⌈1 + ‖z - 1‖⌉₊ with hMdef
  have hMbound : 1 + ‖z - 1‖ ≤ (M : ℝ) := Nat.le_ceil _
  have hM1R : (1 : ℝ) ≤ M := by linarith [norm_nonneg (z - 1)]
  have hM1 : 1 ≤ M := by exact_mod_cast hM1R
  have hMpos : (0 : ℝ) < M := by linarith
  have hMupper : (M : ℝ) ≤ 2 + ‖z - 1‖ := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 + ‖z - 1‖)
    dsimp only [M]
    linarith
  have hmaj : Summable (fun n : ℕ => ‖z - 1‖ / ((n : ℝ) + 1) ^ 2) := by
    refine (Complex.summable_one_div_natCast_add_one_sq.mul_left ‖z - 1‖).congr ?_
    intro n
    rw [mul_one_div]
  have hnorm : Summable (fun n : ℕ => ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (norm_digamma_summand_le hz) hmaj
  have hhead : (∑ n ∈ Finset.range M, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹)).re ≤
      1 + Real.log M := by
    rw [Complex.re_sum]
    calc
      ∑ n ∈ Finset.range M, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹).re ≤
          ∑ n ∈ Finset.range M, ((n : ℝ) + 1)⁻¹ :=
        Finset.sum_le_sum fun n _ => re_digamma_summand_le hz n
      _ = (harmonic M : ℝ) := Complex.sum_inv_natCast_add_one_real M
      _ ≤ 1 + Real.log M := harmonic_le_one_add_log M
  have hshift_norm : Summable (fun i : ℕ =>
      ‖(((i + M : ℕ) : ℂ) + 1)⁻¹ - (z + (i + M : ℕ))⁻¹‖) :=
    (summable_nat_add_iff M).mpr hnorm
  have hshift_maj : Summable (fun i : ℕ =>
      ‖z - 1‖ / (((i + M : ℕ) : ℝ) + 1) ^ 2) :=
    (summable_nat_add_iff M).mpr hmaj
  have htail : ‖∑' i : ℕ,
      ((((i + M : ℕ) : ℂ) + 1)⁻¹ - (z + (i + M : ℕ))⁻¹)‖ ≤ 1 := by
    calc
      ‖∑' i : ℕ, ((((i + M : ℕ) : ℂ) + 1)⁻¹ - (z + (i + M : ℕ))⁻¹)‖ ≤
          ∑' i : ℕ, ‖(((i + M : ℕ) : ℂ) + 1)⁻¹ - (z + (i + M : ℕ))⁻¹‖ :=
        norm_tsum_le_tsum_norm hshift_norm
      _ ≤ ∑' i : ℕ, ‖z - 1‖ / (((i + M : ℕ) : ℝ) + 1) ^ 2 :=
        hshift_norm.tsum_le_tsum (fun i => norm_digamma_summand_le hz (i + M)) hshift_maj
      _ = ‖z - 1‖ * ∑' i : ℕ, 1 / (((i + M : ℕ) : ℝ) + 1) ^ 2 := by
        rw [← tsum_mul_left]
        exact tsum_congr fun i => (mul_one_div _ _).symm
      _ ≤ ‖z - 1‖ * (M : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (Complex.tsum_one_div_natCast_add_add_one_sq_le hM1)
          (norm_nonneg _)
      _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hMpos]
        linarith
  have hsplit := hsum.summable.sum_add_tsum_nat_add M
  have hreal := congrArg Complex.re hsplit
  rw [hsum.tsum_eq, add_re, add_re, ofReal_re] at hreal
  have htail_re := (re_le_norm _).trans htail
  have hgamma : 0 ≤ Real.eulerMascheroniConstant :=
    le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) Real.one_half_lt_eulerMascheroniConstant.le
  have hlog : Real.log M ≤ Real.log (2 + ‖z - 1‖) :=
    Real.log_le_log hMpos hMupper
  linarith

/-- The explicit gamma-factor bound, uniformly for either character parity. -/
theorem digamma_parity_bound (k : ℕ) (hk : k = 0 ∨ k = 1) (t : ℝ) :
    (digamma (((2 + k : ℂ) + (t : ℂ) * I) / 2)).re ≤
      2 + Real.log (4 + |t|) := by
  set z : ℂ := ((2 + k : ℂ) + (t : ℂ) * I) / 2
  have hz : 1 ≤ z.re := by
    rcases hk with rfl | rfl <;> norm_num [z]
  have hnorm : ‖z - 1‖ ≤ 2 + |t| := by
    have h := norm_le_abs_re_add_abs_im (z - 1)
    dsimp only [z] at ⊢
    rcases hk with rfl | rfl
    · simp [z, abs_div] at h
      norm_num
      linarith [abs_nonneg t]
    · norm_num [z, abs_div] at h ⊢
      linarith [abs_nonneg t]
  exact (digamma_re_le hz).trans (by
    exact _root_.add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith)))

/-- The positive telescoping majorant used for a horizontal digamma difference. -/
theorem hasSum_reciprocal_difference {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => (x + n)⁻¹ - (x + (n + 1 : ℕ))⁻¹) x⁻¹ := by
  have hu : Tendsto (fun n : ℕ => (x + n)⁻¹) atTop (𝓝 0) := by
    apply Filter.Tendsto.inv_tendsto_atTop
    exact tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  have hnonneg : ∀ n : ℕ, 0 ≤ (x + n)⁻¹ - (x + (n + 1 : ℕ))⁻¹ := by
    intro n
    have hpos : 0 < x + n := by positivity
    have hle : x + (n : ℝ) ≤ x + (n + 1 : ℕ) := by push_cast; linarith
    exact sub_nonneg.mpr (inv_anti₀ hpos hle)
  apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg x⁻¹).mpr
  have heq : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ((x + n)⁻¹ - (x + (n + 1 : ℕ))⁻¹) =
        x⁻¹ - (x + N)⁻¹ := by
    intro N
    simpa using Finset.sum_range_sub' (fun n : ℕ => (x + n)⁻¹) N
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub hu

/-- A pointwise telescoping majorant for the difference series. -/
theorem norm_reciprocal_difference_le {z : ℂ} (hz : 0 < z.re) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (n : ℕ) :
    ‖(z + n)⁻¹ - (z + (v : ℂ) + n)⁻¹‖ ≤
      (z.re + n)⁻¹ - (z.re + (n + 1 : ℕ))⁻¹ := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hApos : 0 < z.re + n := by linarith
  have hBpos : 0 < z.re + n + v := by linarith
  have hCpos : 0 < z.re + n + 1 := by linarith
  have hAne : z + n ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, zero_re] at this
    linarith
  have hBne : z + (v : ℂ) + n ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, ofReal_re, zero_re] at this
    linarith
  have hAnorm : z.re + n ≤ ‖z + n‖ := by
    simpa only [add_re, natCast_re] using re_le_norm (z + n)
  have hBnorm : z.re + n + v ≤ ‖z + (v : ℂ) + n‖ := by
    have h := re_le_norm (z + (v : ℂ) + n)
    simp only [add_re, natCast_re, ofReal_re] at h
    linarith
  calc
    ‖(z + n)⁻¹ - (z + (v : ℂ) + n)⁻¹‖ =
        v / (‖z + n‖ * ‖z + (v : ℂ) + n‖) := by
      rw [inv_sub_inv hAne hBne]
      have heq : z + (v : ℂ) + n - (z + n) = (v : ℂ) := by ring
      rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv0]
    _ ≤ v / ((z.re + n) * (z.re + n + v)) := by gcongr
    _ = (z.re + n)⁻¹ - (z.re + n + v)⁻¹ := by
      field_simp [hApos.ne', hBpos.ne']
      ring
    _ ≤ (z.re + n)⁻¹ - (z.re + (n + 1 : ℕ))⁻¹ := by
      have hinv : (z.re + (n + 1 : ℕ))⁻¹ ≤ (z.re + n + v)⁻¹ := by
        apply inv_anti₀ hBpos
        push_cast
        linarith
      linarith

set_option maxHeartbeats 1000000 in
/-- A horizontal displacement by any real `v ∈ [0,1]` costs at most `1 / re z`. -/
theorem norm_digamma_add_sub_le {z : ℂ} (hz : 0 < z.re) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ‖digamma (z + (v : ℂ)) - digamma z‖ ≤ 1 / z.re := by
  have hsv := Complex.hasSum_digamma_of_re_pos (z₀ := z + (v : ℂ))
    (by simp only [add_re, ofReal_re]; linarith : 0 < (z + (v : ℂ)).re)
  have hsz := Complex.hasSum_digamma_of_re_pos (z₀ := z) hz
  have hs : HasSum (fun n : ℕ => (z + n)⁻¹ - (z + (v : ℂ) + n)⁻¹)
      (digamma (z + (v : ℂ)) - digamma z) := by
    convert hsv.sub hsz using 1
    · funext n
      ring
    · ring
  have htel := hasSum_reciprocal_difference hz
  have hnorm : Summable (fun n : ℕ => ‖(z + n)⁻¹ - (z + (v : ℂ) + n)⁻¹‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (norm_reciprocal_difference_le hz hv0 hv1) htel.summable
  calc
    ‖digamma (z + (v : ℂ)) - digamma z‖ =
        ‖∑' n : ℕ, ((z + n)⁻¹ - (z + (v : ℂ) + n)⁻¹)‖ := by rw [hs.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(z + n)⁻¹ - (z + (v : ℂ) + n)⁻¹‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, ((z.re + n)⁻¹ - (z.re + (n + 1 : ℕ))⁻¹) :=
      hnorm.tsum_le_tsum (norm_reciprocal_difference_le hz hv0 hv1) htel.summable
    _ = 1 / z.re := by rw [htel.tsum_eq, one_div]

/-- The particular displacement and half-plane used at `s = 1/4 + it`. -/
theorem norm_digamma_add_seven_eighths_sub_le {z : ℂ} (hz : 1 / 8 ≤ z.re) :
    ‖digamma (z + (7 / 8 : ℂ)) - digamma z‖ ≤ 1 / z.re := by
  have h := norm_digamma_add_sub_le (z := z) (v := 7 / 8) (by linarith)
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end PaperADigammaBound

#print axioms PaperADigammaBound.norm_digamma_summand_le
#print axioms PaperADigammaBound.re_digamma_summand_le
#print axioms PaperADigammaBound.digamma_re_le
#print axioms PaperADigammaBound.digamma_parity_bound
#print axioms PaperADigammaBound.hasSum_reciprocal_difference
#print axioms PaperADigammaBound.norm_reciprocal_difference_le
#print axioms PaperADigammaBound.norm_digamma_add_sub_le
#print axioms PaperADigammaBound.norm_digamma_add_seven_eighths_sub_le
