/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Freq.Statistic
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import Mathlib.MeasureTheory.Order.Lattice

/-! Effective arrangements and the normalized maximum for one shell. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The dyadic exponent set whose image is the finite set of marked radii. -/
noncomputable def cxFreqExponents (h₀ : ℝ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (k + 1)).filter fun j => 2 ^ j * k ^ 19 ∈ markRadii h₀ k

theorem cxFreq_markRadii_image (h₀ : ℝ) (k : ℕ) :
    (cxFreqExponents h₀ k).image (fun j => 2 ^ j * k ^ 19) = markRadii h₀ k := by
  classical
  ext r
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hj).2
  · intro h
    obtain ⟨j, hj, rfl, _, _⟩ := (mem_markRadii_iff h₀ k r).mp h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩, rfl⟩

theorem cxFreq_radius_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun j : ℕ => 2 ^ j * k ^ 19) :=
  fun _ _ he => (Nat.pow_right_injective (by decide : 1 < 2))
    (mul_right_cancel₀ (pow_ne_zero _ hk.ne') he)

/-- The radii with exponents between the shell exponent and the test exponent. -/
noncomputable def cxFreqEffective (R : Finset ℕ) (k a j : ℕ) : Finset ℕ :=
  (R.filter (fun m => a ≤ m ∧ m ≤ j)).image (fun m => 2 ^ m * k ^ 19)

theorem cxFreq_effective_card (R : Finset ℕ) (k a j : ℕ) :
    (cxFreqEffective R k a j).card ≤ (j - a) + 1 := by
  refine Finset.card_image_le.trans ((Finset.card_le_card (t := Finset.Icc a j) ?_).trans ?_)
  · intro m hm
    exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hm).2
  · rw [Nat.card_Icc]
    omega

/-- The finite list of arrangements, samples, and tested cutoffs at one radius. -/
noncomputable def cxFreqEntries
    (d k a j : ℕ) (R : Finset ℕ) (o ō : Site) (I : ℤ × ℤ) :
    Finset (Finset ℕ × Bool × Option ℤ) :=
  ((cxFreqEffective R k a j).powerset ×ˢ (Finset.univ : Finset Bool)).biUnion fun p =>
    (cxFreqChoices d (pairSite o ō p.2) I).image (fun q => (p.1, p.2, q))

theorem cxFreq_mem_entries {d k a j : ℕ} {R : Finset ℕ} {o ō : Site} {I : ℤ × ℤ}
    {A : Finset ℕ} {e : Bool} {q : Option ℤ} :
    (A, e, q) ∈ cxFreqEntries d k a j R o ō I ↔
      A ⊆ cxFreqEffective R k a j ∧ q ∈ cxFreqChoices d (pairSite o ō e) I := by
  classical
  simp only [cxFreqEntries, Finset.mem_biUnion, Finset.mem_product, Finset.mem_powerset,
    Finset.mem_univ, and_true, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨B, f, hB, v, hv, rfl, rfl, rfl⟩
    exact ⟨hB, hv⟩
  · exact fun ⟨hA, hq⟩ => ⟨A, e, hA, q, hq, rfl, rfl, rfl⟩

theorem cxFreq_entries_card (d k a j : ℕ) (R : Finset ℕ) (o ō : Site) (I : ℤ × ℤ)
    (M : ℕ) (hM : ∀ e : Bool, (cxFreqChoices d (pairSite o ō e) I).card ≤ M) :
    (cxFreqEntries d k a j R o ō I).card ≤ 4 * 2 ^ (j - a) * M := by
  classical
  unfold cxFreqEntries
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ (cxFreqEffective R k a j).powerset ×ˢ (Finset.univ : Finset Bool), M :=
      Finset.sum_le_sum fun p _ => Finset.card_image_le.trans (hM p.2)
    _ = 2 ^ (cxFreqEffective R k a j).card * 2 * M := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_powerset]
      rfl
    _ ≤ _ := by
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (cxFreq_effective_card R k a j)
      rw [pow_succ] at hh
      calc
        _ ≤ (2 ^ (j - a) * 2) * 2 * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul_right 2 hh)
        _ = _ := by ring

/-- The ratio of two dyadic lengths is the dyadic factor at their exponent distance. -/
theorem cxFreq_chi_dyadic (L : ℝ) (hL : 0 < L) (a j : ℕ) :
    chiRatio ((2 : ℝ) ^ a * L) ((2 : ℝ) ^ j * L) = (2 : ℝ) ^ (j - a + (a - j)) := by
  unfold chiRatio
  rw [mul_div_mul_right _ _ hL.ne', mul_div_mul_right _ _ hL.ne']
  rcases le_total a j with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, max_eq_right]
    · conv_rhs => rw [← mul_div_cancel_right₀ ((2 : ℝ) ^ (j - a)) (by positivity : (2 : ℝ) ^ a ≠ 0),
        ← pow_add, Nat.sub_add_cancel h]
    · have hpow : (2 : ℝ) ^ a ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
      exact (div_le_one_of_le₀ hpow (by positivity)).trans ((one_le_div (by positivity)).mpr hpow)
  · rw [Nat.sub_eq_zero_of_le h, zero_add, max_eq_left]
    · conv_rhs => rw [← mul_div_cancel_right₀ ((2 : ℝ) ^ (a - j)) (by positivity : (2 : ℝ) ^ j ≠ 0),
        ← pow_add, Nat.sub_add_cancel h]
    · have hpow : (2 : ℝ) ^ j ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h
      exact (div_le_one_of_le₀ hpow (by positivity)).trans ((one_le_div (by positivity)).mpr hpow)

section Arrangement

variable (μ : PtNorm 1) (t : ℝ) (k : ℕ) (c₁ uStar ε Cε D : ℝ) (o ō : Site)

/-- One tested interval variable after the chosen arrangement. -/
noncomputable def cxFreqArranged (I : ℤ × ℤ) (p : Finset ℕ × Bool × Option ℤ)
    (z : PairSample) : ℝ≥0∞ :=
  cxFreqStatistic μ t k c₁ uStar ε Cε (pairSite o ō p.2.1) I p.2.2
    (sampleOf p.2.1 (arrangement (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō)
      p.1 z))

/-- The normalized maximum over all tested radii. -/
noncomputable def cxFreqMax (R : Finset ℕ) (a : ℕ) (I : ℤ × ℤ) (α : ℝ)
    (z : PairSample) : ℝ≥0∞ :=
  R.sup fun j => (cxFreqEntries (respShift μ k t) k a j R o ō I).sup fun p =>
    cxFreqArranged μ t k c₁ uStar ε Cε D o ō I p z *
      ENNReal.ofReal (((2 : ℝ) ^ (j - a + (a - j))) ^ (-α))

theorem cxFreq_arranged_mp (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (p : Finset ℕ × Bool × Option ℤ) :
    MeasurePreserving (fun z : PairSample =>
      (⟨p.2.2.map fun v : ℤ => ((v : ℝ) : EReal), false, false⟩ : OptionKind).field
        (k ^ 19) t (respShift μ k t) (pairSite o ō p.2.1).1
        (primaryField (sampleOf p.2.1 (arrangement (swapRegion μ t k D o) (siteShift (k ^ 19)
          (respShift μ k t) o ō) p.1 z)))
        (auxField (sampleOf p.2.1 (arrangement (swapRegion μ t k D o) (siteShift (k ^ 19)
          (respShift μ k t) o ō) p.1 z))))
      (pairLaw F) P :=
  (cxFreq_measurePreserving_field F hP _ _ _ _ _).comp
    ((cxFreq_measurePreserving_sample F _).comp (measurePreserving_arrangement F _ _ _))

private theorem cxFreq_measurable_finsetSup {ι : Type*} (s : Finset ι)
    (f : ι → PairSample → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun z => s.sup fun i => f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sup_insert]
    exact (hf i (Finset.mem_insert_self _ _)).sup (ih fun j hj => hf j (Finset.mem_insert_of_mem
      hj))

theorem cxFreq_measurable_max (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (R : Finset ℕ) (a : ℕ) (I : ℤ × ℤ) (α : ℝ) :
    Measurable (cxFreqMax μ t k c₁ uStar ε Cε D o ō R a I α) := by
  unfold cxFreqMax
  refine cxFreq_measurable_finsetSup _ _ fun j _ => cxFreq_measurable_finsetSup _ _ fun p _ => ?_
  exact ((measurable_intervalZ ..).comp
    (cxFreq_arranged_mp μ t k D o ō F P hP p).measurable).mul_const _

theorem cxFreq_max_agree
    (h_one_intervalZ_congr : ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ)
      (c₁ uStar ε Cε : ℝ) {ω ω' : Config 1}
      (_hω : ∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer L i e) → ω e = ω' e),
      intervalZ μ t h L a b c₁ uStar ε Cε ω =
        intervalZ μ t h L a b c₁ uStar ε Cε ω')
    (hk : 0 < k) (R : Finset ℕ) (a : ℕ) (I : ℤ × ℤ) (α : ℝ)
    {x y : PairSample} (hxy : EqOn x y (cxFreqBand (k ^ 19) (respShift μ k t) o ō I)) :
    cxFreqMax μ t k c₁ uStar ε Cε D o ō R a I α x =
      cxFreqMax μ t k c₁ uStar ε Cε D o ō R a I α y := by
  unfold cxFreqMax
  refine Finset.sup_congr rfl fun j _ => Finset.sup_congr rfl fun p _ => ?_
  apply congrArg (· * _)
  unfold cxFreqArranged cxFreqStatistic
  refine h_one_intervalZ_congr μ t _ (k ^ 19) _ _ c₁ uStar ε Cε ?_
  rintro f ⟨i, ha, hb, _, hi⟩
  refine cxFreq_field_agree _ _ _ _ _ _ _ ?_ (hi ▸ ha) (hi ▸ hb)
  intro c hc hd
  refine hxy (cxFreq_regionSwapFun_mem _ ?_)
  exact (cxFreq_mem_band (pow_pos hk _) _ _ _ _ _).mpr ⟨hc, hd⟩

private theorem cxFreq_arrangement_eq_on {A B : Finset ℕ} {e : Bool} {f : Edge 1}
    (hAB : ∀ l, (e, (WeightKind.primary, f)) ∈ pairRegion (swapRegion μ t k D o l)
      (siteShift (k ^ 19) (respShift μ k t) o ō) → (l ∈ A ↔ l ∈ B)) (z : PairSample) :
    arrangement (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō) A z (e,
      (WeightKind.primary, f)) =
      arrangement (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō) B z (e,
        (WeightKind.primary, f)) := by
  classical
  unfold arrangement regionSwap
  congr 1
  change regionSwapFun _ _ _ = regionSwapFun _ _ _
  let c : RCoord := (WeightKind.primary, f)
  have he (v : RCoord) (hv : ∀ l, v ∈ swapRegion μ t k D o l →
      (e, c) ∈ pairRegion (swapRegion μ t k D o l) (siteShift (k ^ 19) (respShift μ k t) o ō)) :
      (A.filter fun l => v ∈ swapRegion μ t k D o l) =
        B.filter fun l => v ∈ swapRegion μ t k D o l := by
    ext l
    simp only [Finset.mem_filter]
    exact and_congr_left fun hl => hAB l (hv l hl)
  cases e with
  | false =>
    have hh := he c (fun _ hl => Or.inl ⟨rfl, hl⟩)
    have hc := congrArg (fun I : Finset ℕ => Odd I.card) hh
    simp [regionSwapFun, c, hc]
  | true =>
    have hh := he ((coordShift (siteShift (k ^ 19) (respShift μ k t) o ō)).symm c) (fun _ hl =>
      Or.inr ⟨rfl, hl⟩)
    have hc := congrArg (fun I : Finset ℕ => Odd I.card) hh
    simp [regionSwapFun, c, hc]

theorem cxFreq_reduce_arrangement
    (h_one_intervalZ_congr : ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (a b : ℤ)
      (c₁ uStar ε Cε : ℝ) {ω ω' : Config 1}
      (_hω : ∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer L i e) → ω e = ω' e),
      intervalZ μ t h L a b c₁ uStar ε Cε ω =
        intervalZ μ t h L a b c₁ uStar ε Cε ω')
    (hk : 0 < k) (R : Finset ℕ) (I : ℤ × ℤ) (a j : ℕ)
    (ha : I.2 - I.1 = (2 : ℤ) ^ a)
    (hfar : a = 0 ∨ (2 : ℤ) ^ a ≤ I.1 ∨ I.2 ≤ -(2 : ℤ) ^ a)
    (A : Finset ℕ) (hA : A ⊆ (R.image (fun l => 2 ^ l * k ^ 19)).filter (· ≤ 2 ^ j * k ^ 19))
    (e : Bool) (q : Option ℤ) (hq : q ∈ cxFreqChoices (respShift μ k t) (pairSite o ō e) I)
    (z : PairSample) :
    cxFreqArranged μ t k c₁ uStar ε Cε D o ō I (A, e, q) z =
      cxFreqArranged μ t k c₁ uStar ε Cε D o ō I (A ∩ cxFreqEffective R k a j, e, q) z := by
  classical
  have hL : 0 < (k ^ 19 : ℕ) := pow_pos hk _
  have hkeep (l : ℕ) (hl : l ∈ A) (hle : 2 ^ a * k ^ 19 ≤ l) :
      l ∈ cxFreqEffective R k a j := by
    obtain ⟨hlR, hlj⟩ := Finset.mem_filter.mp (hA hl)
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hlR
    have h₁ := (Nat.le_of_mul_le_mul_right hle hL)
    have h₂ := (Nat.le_of_mul_le_mul_right hlj hL)
    exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm,
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₁,
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₂⟩, rfl⟩
  rcases hfar with rfl | hfar
  · have h : A ⊆ cxFreqEffective R k 0 j := by
      intro l hl
      apply hkeep l hl
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hA hl)).1
      simp only [pow_zero, one_mul]
      exact Nat.le_mul_of_pos_left _ (pow_pos (by decide : (0 : ℕ) < 2) m)
    rw [Finset.inter_eq_left.mpr h]
  · have hn : I ≠ (0, 1) := by
      rintro rfl
      have hpos : (0 : ℤ) < 2 ^ a := by positivity
      rcases hfar with hh | hh <;> omega
    have hq' : q = none := by simpa [cxFreqChoices, hn] using hq
    subst q
    unfold cxFreqArranged cxFreqStatistic
    refine h_one_intervalZ_congr μ t _ (k ^ 19) _ _ c₁ uStar ε Cε ?_
    rintro f ⟨i, hi, hj, hf⟩
    change arrangement _ _ A z _ = arrangement _ _ (A ∩ cxFreqEffective R k a j) z _
    apply cxFreq_arrangement_eq_on
    intro l hl
    rw [Finset.mem_inter]
    refine ⟨fun h => ⟨h, hkeep l h ?_⟩, And.left⟩
    exact le_of_not_gt fun hlt => cxFreq_notMem_swap_of_lt μ t D k hk o ō hfar hi hj hf hlt hl

end Arrangement
end FPPCurvature
