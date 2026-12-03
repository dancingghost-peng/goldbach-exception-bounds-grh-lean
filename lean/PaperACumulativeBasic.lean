import GoldbachAudit.CertificateA

/-! Actual cumulative exception sets and the explicitly stated external
finite-verification premise. No assertion of finite verification is axiomatized. -/

noncomputable section
open Finset
set_option autoImplicit false

namespace GoldbachAudit.PaperA

def FiniteGoldbachVerification (V : ℝ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → (n : ℝ) ≤ V → Even n → GoldbachAudit.Reduction.Represents n

def cumulativeExceptions (Y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 4 ⌊Y⌋₊).filter (fun n => Even n ∧ ¬ GoldbachAudit.Reduction.Represents n)

theorem mem_cumulativeExceptions {Y : ℝ} (hY : 0 ≤ Y) (n : ℕ) :
    n ∈ cumulativeExceptions Y ↔ 4 ≤ n ∧ (n : ℝ) ≤ Y ∧ Even n ∧
      ¬ GoldbachAudit.Reduction.Represents n := by
  classical
  simp only [cumulativeExceptions, Finset.mem_filter, Finset.mem_Icc,
    Nat.le_floor_iff hY, and_assoc]

theorem cumulativeExceptions_eq_empty_of_verification {Y V : ℝ}
    (hY : 0 ≤ Y) (hYV : Y ≤ V) (hVerification : FiniteGoldbachVerification V) :
    cumulativeExceptions Y = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hFour, hUpper, hEven, hNot⟩ := (mem_cumulativeExceptions hY n).mp hn
  exact hNot (hVerification n hFour (hUpper.trans hYV) hEven)

theorem cumulativeExceptions_split {Y : ℝ} (hY : 8 ≤ Y) :
    cumulativeExceptions Y = cumulativeExceptions (Y / 2) ∪ dyadicExceptions (Y / 2) := by
  classical
  ext n
  rw [Finset.mem_union, mem_cumulativeExceptions (by linarith : 0 ≤ Y),
    mem_cumulativeExceptions (by linarith : 0 ≤ Y / 2),
    mem_dyadicExceptions (by linarith : 0 ≤ Y / 2)]
  constructor
  · rintro ⟨hFour, hUpper, hEven, hNot⟩
    by_cases hHalf : (n : ℝ) ≤ Y / 2
    · exact Or.inl ⟨hFour, hHalf, hEven, hNot⟩
    · exact Or.inr ⟨lt_of_not_ge hHalf, by linarith, hEven, hNot⟩
  · rintro (⟨hFour, hUpper, hEven, hNot⟩ | ⟨hLower, hUpper, hEven, hNot⟩)
    · exact ⟨hFour, by linarith, hEven, hNot⟩
    · have hFour : 4 ≤ n := by
        have hReal : (4 : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast hReal
      exact ⟨hFour, by linarith, hEven, hNot⟩

theorem cumulativeExceptions_split_disjoint {Y : ℝ} (hY : 0 ≤ Y) :
    Disjoint (cumulativeExceptions (Y / 2)) (dyadicExceptions (Y / 2)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro n hn hd
  have hLeft := ((mem_cumulativeExceptions (by linarith : 0 ≤ Y / 2) n).mp hn).2.1
  have hRight := ((mem_dyadicExceptions (by linarith : 0 ≤ Y / 2) n).mp hd).1
  linarith

theorem cumulativeExceptions_card_split {Y : ℝ} (hY : 8 ≤ Y) :
    (cumulativeExceptions Y).card = (cumulativeExceptions (Y / 2)).card +
      (dyadicExceptions (Y / 2)).card := by
  rw [cumulativeExceptions_split hY,
    Finset.card_union_of_disjoint (cumulativeExceptions_split_disjoint (by linarith : 0 ≤ Y))]

end GoldbachAudit.PaperA

#check GoldbachAudit.PaperA.cumulativeExceptions_card_split
#print axioms GoldbachAudit.PaperA.cumulativeExceptions_card_split
