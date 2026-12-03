import PaperACumulativeBasic

/-! Actual finite-verification overlap, by the injection n -> n / 2. -/

noncomputable section

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem dyadicOverlapCountFromVerification {X : ℝ} (hX : 2 * 10 ^ 18 ≤ X)
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18)) :
    (dyadicExceptions X).card ≤ ⌊X⌋₊ - max ⌊X / 2⌋₊ (2 * 10 ^ 18) := by
  classical
  have hX0 : 0 ≤ X := by linarith
  have hMap : Set.MapsTo (fun n : ℕ => n / 2) (dyadicExceptions X)
      (Finset.Ioc (max ⌊X / 2⌋₊ (2 * 10 ^ 18)) ⌊X⌋₊) := by
    intro n hn
    obtain ⟨hLow, hUpper, hEven, hNot⟩ := (mem_dyadicExceptions hX0 n).mp hn
    have hDouble : 2 * (n / 2) = n := Nat.mul_div_cancel' hEven.two_dvd
    have hReal : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hDouble
    have hFour : 4 ≤ n := by
      have hFourReal : (4 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast hFourReal
    have hOutside : 4 * 10 ^ 18 < (n : ℝ) := by
      by_contra h
      exact hNot (hVerification n hFour (le_of_not_gt h) hEven)
    apply Finset.mem_Ioc.mpr
    constructor
    · apply max_lt
      · apply (Nat.floor_lt (by linarith : 0 ≤ X / 2)).mpr
        linarith
      · have h : (2 * 10 ^ 18 : ℝ) < ((n / 2 : ℕ) : ℝ) := by linarith
        exact_mod_cast h
    · apply (Nat.le_floor_iff hX0).mpr
      linarith
  have hInj : (dyadicExceptions X : Set ℕ).InjOn (fun n : ℕ => n / 2) := by
    intro n hn m hm hEq
    have hnEven := ((mem_dyadicExceptions hX0 n).mp hn).2.2.1
    have hmEven := ((mem_dyadicExceptions hX0 m).mp hm).2.2.1
    change n / 2 = m / 2 at hEq
    calc
      n = 2 * (n / 2) := (Nat.mul_div_cancel' hnEven.two_dvd).symm
      _ = 2 * (m / 2) := by rw [hEq]
      _ = m := Nat.mul_div_cancel' hmEven.two_dvd
  have hCard := Finset.card_le_card_of_injOn (fun n : ℕ => n / 2) hMap hInj
  simpa only [Nat.card_Ioc] using hCard

theorem dyadicCountMinFromVerification {X A : ℝ} (hX : 2 * 10 ^ 18 ≤ X)
    (hVerification : FiniteGoldbachVerification (4 * 10 ^ 18))
    (hAnalytic : ((dyadicExceptions X).card : ℤ) ≤ ⌊A⌋) :
    ((dyadicExceptions X).card : ℤ) ≤
      min ⌊A⌋ ((⌊X⌋₊ - max ⌊X / 2⌋₊ (2 * 10 ^ 18) : ℕ) : ℤ) := by
  apply le_min hAnalytic
  exact_mod_cast dyadicOverlapCountFromVerification hX hVerification

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.dyadicOverlapCountFromVerification
#print axioms GoldbachAudit.PaperA.dyadicOverlapCountFromVerification
#check GoldbachAudit.PaperA.dyadicCountMinFromVerification
#print axioms GoldbachAudit.PaperA.dyadicCountMinFromVerification
