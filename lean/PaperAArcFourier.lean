import PaperAArcIntegrals
import PaperAContinuousTruncation

/-!
Exact Fourier transport for the actual rational arc model. In particular,
the real interval in each term is the original radius of the paper.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

set_option autoImplicit false

namespace GoldbachAudit.PaperA

theorem paperFourier_coe_eq_phase (n : ℤ) (t : ℝ) :
    fourier n (t : AddCircle (1 : ℝ)) = paperPhase (n : ℝ) t := by
  rw [fourier_coe_apply]
  unfold paperPhase
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
    Complex.ofReal_one, div_one]
  congr 1
  ring

theorem paperFourier_eval_add (n : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem paperFourier_norm (n : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem paperArcRadius_pos_lt_half {X : ℝ} (hX : 4 ≤ X) {h : ℕ} (hh : 0 < h) :
    0 < paperArcRadius X h ∧ paperArcRadius X h < 1 / 2 := by
  have hp : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hQ : (1 : ℝ) ≤ (⌊Real.sqrt X⌋₊ : ℝ) := by
    apply Nat.one_le_cast.mpr
    exact Nat.floor_pos.mpr ((Real.le_sqrt (by norm_num) (by linarith)).2 (by norm_num; linarith))
  have hmul : (1 : ℝ) ≤ (h : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ) :=
    by simpa only [one_mul] using mul_le_mul hp hQ (by norm_num) (by linarith)
  unfold paperArcRadius
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith

theorem paperArc_indicator_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (hrHalf : r < 1 / 2) (f : ℝ → E) :
    (∫ t in Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1), (Icc (-r) r).indicator f t) =
      ∫ t in (-r)..r, f t := by
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hsub : Icc (-r) r ⊆ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  rw [inter_eq_left.mpr hsub, intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← integral_Icc_eq_integral_Ioc]

theorem paperArcTerm_square_phase_integrable (X : ℝ) (h a : ℕ) (n : ℤ) :
    Integrable (fun x : AddCircle (1 : ℝ) => paperArcTerm X h a x ^ 2 * fourier (-n) x)
      AddCircle.haarAddCircle := by
  apply (integrable_norm_iff (by
    exact (((paperArcTerm_measurable X h a).pow_const 2).mul
      (fourier (-n)).continuous.measurable).aestronglyMeasurable)).mp
  simpa only [norm_mul, norm_pow, paperFourier_norm, mul_one] using
    paperArcTerm_norm_square_integrable X h a

/-- Exact coefficient of one actual rational arc, with its original width. -/
theorem paperArcTerm_square_fourier_integral {X : ℝ} (hX : 4 ≤ X)
    {h : ℕ} (hh : 0 < h) (a : ℕ) (n : ℤ) :
    (∫ x : AddCircle (1 : ℝ), paperArcTerm X h a x ^ 2 * fourier (-n) x
      ∂AddCircle.haarAddCircle) =
      paperArcCoefficient h ^ 2 * paperPhase (-(n : ℝ) / h) a *
        ∫ beta in (-(paperArcRadius X h))..(paperArcRadius X h),
          paperContinuousTerm X beta ^ 2 * paperPhase (-(n : ℝ)) beta := by
  let c : AddCircle (1 : ℝ) := (((a : ℝ) / h : ℝ) : AddCircle (1 : ℝ))
  let f : ℝ → ℂ := fun beta => paperContinuousTerm X beta ^ 2 * paperPhase (-(n : ℝ)) beta
  have hphase : fourier (-n) c = paperPhase (-(n : ℝ) / h) a := by
    rw [paperFourier_coe_eq_phase]
    simp only [Int.cast_neg]
    unfold paperPhase
    congr 1
    push_cast
    ring
  have hfactor (x : AddCircle (1 : ℝ)) :
      paperArcTerm X h a x ^ 2 * fourier (-n) x =
        (paperArcCoefficient h ^ 2 * fourier (-n) c) *
          (Icc (-(paperArcRadius X h)) (paperArcRadius X h)).indicator f
            (paperArcCoordinate (x - c)) := by
    have hx : x = (paperArcCoordinate (x - c) : AddCircle (1 : ℝ)) + c := by
      rw [paperArcCoordinate_coe]
      abel
    have hFourier : fourier (-n) x =
        paperPhase (-(n : ℝ)) (paperArcCoordinate (x - c)) * fourier (-n) c := by
      conv_lhs => rw [hx, paperFourier_eval_add, paperFourier_coe_eq_phase]
      simp only [Int.cast_neg]
    rw [hFourier]
    unfold paperArcTerm
    change (if |paperArcCoordinate (x - c)| ≤ paperArcRadius X h then _ else _) ^ 2 * _ = _
    split_ifs with hArc
    · have hmem : paperArcCoordinate (x - c) ∈
          Icc (-(paperArcRadius X h)) (paperArcRadius X h) := abs_le.mp hArc
      rw [Set.indicator_of_mem hmem]
      dsimp [f]
      ring
    · have hnot : paperArcCoordinate (x - c) ∉
          Icc (-(paperArcRadius X h)) (paperArcRadius X h) := fun hmem => hArc (abs_le.mpr hmem)
      simp only [Set.indicator_of_notMem hnot, zero_pow (by norm_num : 2 ≠ 0),
        zero_mul, mul_zero]
  calc
    _ = (paperArcCoefficient h ^ 2 * fourier (-n) c) *
        ∫ x : AddCircle (1 : ℝ),
          (Icc (-(paperArcRadius X h)) (paperArcRadius X h)).indicator f
            (paperArcCoordinate (x - c)) ∂AddCircle.haarAddCircle := by
      simp_rw [hfactor]
      exact integral_const_mul _ _
    _ = _ := by
      rw [paperArcCoordinate_translate_integral,
        paperArc_indicator_integral (paperArcRadius_pos_lt_half hX hh).1.le
          (paperArcRadius_pos_lt_half hX hh).2, hphase]

theorem paperMajorModel_pow_eq_sum {X : ℝ} (hX : 4 ≤ X)
    (n : ℕ) (hn : 0 < n) (x : AddCircle (1 : ℝ)) :
    paperMajorModel X x ^ n =
      ∑ h ∈ paperMajorDenominators X, ∑ a ∈ paperMajorNumerators h,
        paperArcTerm X h a x ^ n := by
  classical
  by_cases hx : x ∈ paperMajorArcs X
  · obtain ⟨h, hh, a, ha, hxa⟩ := hx
    rw [paperMajorModel_eq_arcTerm hX hh ha hxa]
    symm
    have hOther : ∀ h' ∈ paperMajorDenominators X,
        ∀ a' ∈ paperMajorNumerators h', (h', a') ≠ (h, a) →
        paperArcTerm X h' a' x ^ n = 0 := by
      intro h' hh' a' ha' hne
      have hnot : ¬ |paperArcCoordinate (x - (((a' : ℝ) / h' : ℝ) :
          AddCircle (1 : ℝ)))| ≤ paperArcRadius X h' := by
        intro hx'
        exact hne (paperMajorArcs_disjoint hX hh' hh ha' ha hx' hxa)
      simp [paperArcTerm, hnot, ne_of_gt hn]
    rw [Finset.sum_eq_single h]
    · rw [Finset.sum_eq_single a]
      · simp [paperArcTerm, hxa]
      · intro a' ha' hne
        exact hOther h hh a' ha' (by intro he; exact hne (Prod.mk.inj he).2)
      · exact fun hnot => False.elim (hnot ha)
    · intro h' hh' hne
      apply Finset.sum_eq_zero
      intro a' ha'
      exact hOther h' hh' a' ha' (by intro he; exact hne (Prod.mk.inj he).1)
    · exact fun hnot => False.elim (hnot hh)
  · rw [paperMajorModel_eq_zero_of_not_mem hx, zero_pow (ne_of_gt hn)]
    symm
    apply Finset.sum_eq_zero
    intro h hh
    apply Finset.sum_eq_zero
    intro a ha
    have hnot : ¬ |paperArcCoordinate (x - (((a : ℝ) / h : ℝ) :
        AddCircle (1 : ℝ)))| ≤ paperArcRadius X h := by
      intro hxa
      exact hx ⟨h, hh, a, ha, hxa⟩
    simp [paperArcTerm, hnot, ne_of_gt hn]

/-- The actual model coefficient is the finite sum of its original local integrals. -/
theorem paperMajorModel_square_fourier_eq_sum {X : ℝ} (hX : 4 ≤ X) (n : ℤ) :
    fourierCoeff (fun x => paperMajorModel X x ^ 2) n =
      ∑ h ∈ paperMajorDenominators X, ∑ a ∈ paperMajorNumerators h,
        paperArcCoefficient h ^ 2 * paperPhase (-(n : ℝ) / h) a *
          ∫ beta in (-(paperArcRadius X h))..(paperArcRadius X h),
            paperContinuousTerm X beta ^ 2 * paperPhase (-(n : ℝ)) beta := by
  unfold fourierCoeff
  simp only [smul_eq_mul]
  calc
    _ = ∫ x : AddCircle (1 : ℝ),
        ∑ h ∈ paperMajorDenominators X, ∑ a ∈ paperMajorNumerators h,
          paperArcTerm X h a x ^ 2 * fourier (-n) x ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards with x
      rw [paperMajorModel_pow_eq_sum hX 2 (by norm_num)]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = ∑ h ∈ paperMajorDenominators X, ∑ a ∈ paperMajorNumerators h,
        ∫ x : AddCircle (1 : ℝ), paperArcTerm X h a x ^ 2 * fourier (-n) x
          ∂AddCircle.haarAddCircle := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro h hh
        exact integral_finsetSum _ (fun a _ => paperArcTerm_square_phase_integrable X h a n)
      · intro h hh
        exact integrable_finsetSum _ (fun a _ => paperArcTerm_square_phase_integrable X h a n)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h hh
      exact Finset.sum_congr rfl (fun a _ => paperArcTerm_square_fourier_integral hX
        (paperMajorDenominator_pos hh) a n)

end GoldbachAudit.PaperA

#print axioms GoldbachAudit.PaperA.paperArcTerm_square_fourier_integral
#print axioms GoldbachAudit.PaperA.paperMajorModel_square_fourier_eq_sum
