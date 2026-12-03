import PaperARamanujanReality
import PaperASingularDefinitions
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The actual reduced rational sums and their divisor decomposition. -/

noncomputable section

open Finset
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

def paperRamanujanSum (h N : ℕ) : ℂ :=
  ∑ a ∈ paperMajorNumerators h, paperPhase (-(N : ℝ) / h) a

/-- The actual phase sum over one gcd fiber is a reduced rational sum. -/
theorem paperRamanujan_gcd_fiber {h d : ℕ} (hh : 0 < h) (hd : d ∣ h) (N : ℕ) :
    (∑ a ∈ (range h).filter (fun a => Nat.gcd h a = d), paperPhase (-(N : ℝ) / h) a) =
      paperRamanujanSum (h / d) N := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hh
  obtain ⟨q, rfl⟩ := hd
  have hq0 : 0 < q := by nlinarith
  rw [Nat.mul_div_cancel_left q hd0]
  unfold paperRamanujanSum
  symm
  apply sum_bij (fun a _ => d * a)
  · intro a ha
    have ha0 := mem_filter.mp ha
    have haLt : a < q := mem_range.mp ha0.1
    apply mem_filter.mpr
    constructor
    · exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left haLt hd0)
    · rw [Nat.gcd_mul_left, ha0.2.symm.gcd_eq_one, mul_one]
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left hd0 hab
  · intro b hb
    have hb0 := mem_filter.mp hb
    have hbLt : b < d * q := mem_range.mp hb0.1
    have hdb : d ∣ b := by rw [← hb0.2]; exact Nat.gcd_dvd_right _ _
    obtain ⟨a, rfl⟩ := hdb
    refine ⟨a, ?_, rfl⟩
    apply mem_filter.mpr
    constructor
    · exact mem_range.mpr ((Nat.mul_lt_mul_left hd0).mp hbLt)
    · have hmul : d * Nat.gcd q a = d * 1 := by
        simpa only [Nat.gcd_mul_left, mul_one] using hb0.2
      have hcop : q.Coprime a := Nat.eq_of_mul_eq_mul_left hd0 hmul
      exact hcop.symm
  · intro a ha
    unfold paperPhase
    congr 1
    push_cast
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
    field_simp [hdC, hqC]

/-- Partition every rational grid into its actual reduced rational centers. -/
theorem paperRamanujan_sum_divisors {h : ℕ} (hh : 0 < h) (N : ℕ) :
    (∑ d ∈ h.divisors, paperRamanujanSum d N) =
      ∑ a ∈ range h, paperPhase (-(N : ℝ) / h) a := by
  rw [← Nat.sum_div_divisors h (fun d => paperRamanujanSum d N)]
  calc
    _ = ∑ d ∈ h.divisors, ∑ a ∈ (range h).filter (fun a => Nat.gcd h a = d),
        paperPhase (-(N : ℝ) / h) a := by
      exact sum_congr rfl (fun d hd => (paperRamanujan_gcd_fiber hh (Nat.dvd_of_mem_divisors hd) N).symm)
    _ = _ := sum_fiberwise_of_maps_to
      (fun a _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left h a, hh.ne'⟩) _

theorem paperGridPhase_eq_stdAddChar {h : ℕ} [NeZero h] (N a : ℕ) :
    paperPhase (-(N : ℝ) / h) a =
      ZMod.stdAddChar ((a : ZMod h) * -(N : ZMod h)) := by
  have hcast : (a : ZMod h) * -(N : ZMod h) = ((-(a : ℤ) * N : ℤ) : ZMod h) := by
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  unfold paperPhase
  congr 1
  push_cast
  ring

/-- Exact orthogonality on the actual complete rational grid. -/
theorem paperGridPhase_sum {h : ℕ} (hh : 0 < h) (N : ℕ) :
    (∑ a ∈ range h, paperPhase (-(N : ℝ) / h) a) =
      if h ∣ N then (h : ℂ) else 0 := by
  let : NeZero h := ⟨hh.ne'⟩
  have hBij : Function.Bijective (fun a : Fin h => (a.val : ZMod h)) := by
    constructor
    · intro a b hab
      apply Fin.ext
      have hv := congrArg ZMod.val hab
      simpa only [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using hv
    · intro a
      exact ⟨⟨a.val, ZMod.val_lt a⟩, ZMod.natCast_zmod_val a⟩
  calc
    _ = ∑ a : Fin h, paperPhase (-(N : ℝ) / h) a := sum_range _
    _ = ∑ a : ZMod h, ZMod.stdAddChar (a * -(N : ZMod h)) :=
      Fintype.sum_bijective _ hBij _ _ (fun a => paperGridPhase_eq_stdAddChar N a.val)
    _ = if -(N : ZMod h) = 0 then (h : ℂ) else 0 := by
      simpa only [ZMod.card, apply_ite, Nat.cast_zero] using
        AddChar.sum_mulShift (-(N : ZMod h)) (ZMod.isPrimitive_stdAddChar h)
    _ = _ := by simp only [neg_eq_zero, ZMod.natCast_eq_zero_iff]

/-- Möbius inversion produces the exact divisor formula for the actual sums. -/
theorem paperRamanujan_divisor_formula {h : ℕ} (hh : 0 < h) (N : ℕ) :
    paperRamanujanSum h N = ∑ d ∈ h.divisors,
      ((ArithmeticFunction.moebius (h / d) : ℤ) : ℂ) * (if d ∣ N then (d : ℂ) else 0) := by
  have hAll : ∀ n > 0, ∑ d ∈ n.divisors, paperRamanujanSum d N =
      (if n ∣ N then (n : ℂ) else 0) := by
    intro n hn
    rw [paperRamanujan_sum_divisors hn N, paperGridPhase_sum hn N]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq).mp hAll h hh
  rw [Nat.sum_divisorsAntidiagonal' (fun d e : ℕ =>
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if e ∣ N then (e : ℂ) else 0))] at hinv
  exact hinv.symm

theorem paperRamanujan_divisor_gcd_formula {h : ℕ} (hh : 0 < h) (N : ℕ) :
    paperRamanujanSum h N = ∑ d ∈ (Nat.gcd h N).divisors,
      ((ArithmeticFunction.moebius (h / d) : ℤ) : ℂ) * (d : ℂ) := by
  rw [paperRamanujan_divisor_formula hh N]
  simp only [mul_ite, mul_zero, ← sum_filter]
  have hsets : h.divisors.filter (fun d => d ∣ N) = (Nat.gcd h N).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdh, _⟩, hdN⟩
      exact ⟨Nat.dvd_gcd hdh hdN, Nat.gcd_ne_zero_left hh.ne'⟩
    · rintro ⟨hdg, _⟩
      exact ⟨⟨hdg.trans (Nat.gcd_dvd_left h N), hh.ne'⟩,
        hdg.trans (Nat.gcd_dvd_right h N)⟩
  rw [hsets]

theorem paperTotient_mobius_divisor_sum {d : ℕ} (hd : 0 < d) :
    (∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℂ) * (e : ℂ)) =
      (Nat.totient d : ℂ) := by
  have hAll : ∀ (n : ℕ), 0 < n → ∑ e ∈ n.divisors, (Nat.totient e : ℂ) = (n : ℂ) := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq).mp hAll d hd
  rw [Nat.sum_divisorsAntidiagonal' (fun e f : ℕ =>
    ((ArithmeticFunction.moebius e : ℤ) : ℂ) * (f : ℂ))] at hinv
  exact hinv

/-- The gcd formula used by the paper, for the actual complex phase sum. -/
theorem paperRamanujan_squarefree {h : ℕ} (hsf : Squarefree h) (N : ℕ) :
    paperRamanujanSum h N = (Nat.totient (Nat.gcd h N) : ℂ) *
      ((ArithmeticFunction.moebius (h / Nat.gcd h N) : ℤ) : ℂ) := by
  have hh : 0 < h := Nat.pos_of_ne_zero hsf.ne_zero
  let d := Nat.gcd h N
  let k := h / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left N hh
  have hdk : d * k = h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h N)
  have hcop : d.Coprime k := Nat.coprime_of_squarefree_mul (by rwa [hdk])
  rw [paperRamanujan_divisor_gcd_formula hh N]
  change (∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (h / e) : ℤ) : ℂ) * (e : ℂ)) = _
  calc
    _ = ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
        ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℂ) * (e : ℂ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro e he
      have hed : e ∣ d := Nat.dvd_of_mem_divisors he
      have hquot : h / e = (d / e) * k := by
        rw [← hdk, mul_comm d k, Nat.mul_div_assoc k hed, mul_comm]
      have hcop' : (d / e).Coprime k := hcop.of_dvd_left (Nat.div_dvd_of_dvd hed)
      rw [hquot, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop']
      push_cast
      ring
    _ = _ := by rw [paperTotient_mobius_divisor_sum hd]; ring

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperRamanujan_sum_divisors
#print axioms GoldbachAudit.PaperA.paperRamanujan_divisor_formula
#print axioms GoldbachAudit.PaperA.paperRamanujan_squarefree
