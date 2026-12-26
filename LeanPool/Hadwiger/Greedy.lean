/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Geometry.Volume.FractionalCovering
public import Mathlib.Tactic.TypeStar

/-!
# Greedy rounding on finite sets

Averaging against a fractional cover produces a translate that removes a fixed
fraction of the remaining points. Iteration gives a measurable-tile generalization
of [Gorodzha, Lemma 2](https://arxiv.org/html/2609.23913v1#S4) in an additive commutative
group with measurable subtraction. The original lemma uses a compact Euclidean tile.
-/

open Set MeasureTheory ConvexGeom
open scoped ENat ENNReal Pointwise

namespace Hadwiger

public section

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E]

open Classical in
/-- Some translate leaves at most the indicated fraction of a finite set uncovered. -/
theorem exists_card_uncovered_le (S : Finset E) {T : Set E} (hT : MeasurableSet T)
    {ν : Measure E} (hν : IsFractionalTranslativeCover (S : Set E) T ν)
    {F : ℝ} (hF : 1 < F) (hMass : ν univ ≤ ENNReal.ofReal F) :
    ∃ z : E, ((S.filter (fun x => x - z ∉ T)).card : ℝ) ≤
      S.card * (1 - 1 / F) := by
  classical
  let covered (z : E) := (S.filter (fun x => x - z ∈ T)).card
  let n := Nat.findGreatest (fun n => ∃ z : E, covered z = n) S.card
  obtain ⟨z, hz⟩ : ∃ z, covered z = n :=
    Nat.findGreatest_spec (P := fun n => ∃ z, covered z = n)
      (m := covered 0) (Finset.card_filter_le _ _) ⟨0, rfl⟩
  have hmax (y : E) : covered y ≤ covered z := by
    rw [hz]
    exact Nat.le_findGreatest (Finset.card_filter_le _ _) ⟨y, rfl⟩
  let fiber (x : E) : Set E := (fun z => x - z) ⁻¹' T
  have hm (x : E) : MeasurableSet (fiber x) := (measurable_const.sub measurable_id) hT
  have hsum (y : E) :
      (covered y : ℝ≥0∞) = ∑ x ∈ S, (fiber x).indicator (fun _ => 1) y := by
    simp [covered, Finset.card_filter, fiber, indicator_apply, -Finset.sum_boole]
  have hi : (S.card : ℝ≥0∞) ≤ ∫⁻ y, (covered y : ℝ≥0∞) ∂ν := by
    simp_rw [hsum]
    rw [lintegral_finsetSum S (fun x _ => measurable_const.indicator (hm x))]
    calc
      (S.card : ℝ≥0∞) = ∑ _x ∈ S, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ x ∈ S, ∫⁻ y, (fiber x).indicator (fun _ => 1) y ∂ν := by
        refine Finset.sum_le_sum fun x hx => ?_
        change 1 ≤ ∫⁻ y, (fiber x).indicator (1 : E → ℝ≥0∞) y ∂ν
        rw [lintegral_indicator_one (hm x)]
        exact hν x hx
  have hmul : (S.card : ℝ≥0∞) ≤ (covered z : ℝ≥0∞) * ENNReal.ofReal F := calc
    (S.card : ℝ≥0∞) ≤ ∫⁻ y, (covered y : ℝ≥0∞) ∂ν := hi
    _ ≤ ∫⁻ _ : E, (covered z : ℝ≥0∞) ∂ν :=
      lintegral_mono fun y => by exact_mod_cast hmax y
    _ = (covered z : ℝ≥0∞) * ν univ := lintegral_const _
    _ ≤ (covered z : ℝ≥0∞) * ENNReal.ofReal F := mul_le_mul_right hMass _
  have hF0 : 0 < F := zero_lt_one.trans hF
  have hreal : (S.card : ℝ) ≤ (covered z : ℝ) * F := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hF0.le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hmul
  have hsplit :
      (covered z : ℝ) + ((S.filter (fun x => x - z ∉ T)).card : ℝ) = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (fun x => x - z ∈ T)
  have hdiv := (div_le_iff₀ hF0).mpr hreal
  refine ⟨z, ?_⟩
  calc
    ((S.filter (fun x => x - z ∉ T)).card : ℝ) ≤ (S.card : ℝ) - S.card / F := by linarith
    _ = S.card * (1 - 1 / F) := by ring

/-- After a fixed number of greedy steps, the residual satisfies a geometric decay bound. -/
theorem exists_greedy_centers (S : Finset E) {T : Set E} (hT : MeasurableSet T)
    {ν : Measure E} (hν : IsFractionalTranslativeCover (S : Set E) T ν)
    {F : ℝ} (hF : 1 < F) (hMass : ν univ ≤ ENNReal.ofReal F) (k : ℕ) :
    ∃ C R : Finset E, C.card ≤ k ∧
      (S : Set E) ⊆ ((C : Set E) + T) ∪ (R : Set E) ∧
      (R.card : ℝ) ≤ S.card * (1 - 1 / F) ^ k := by
  classical
  have hq : 0 ≤ 1 - 1 / F := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hF)).mpr hF.le)
  induction k generalizing S with
  | zero =>
    exact ⟨∅, S, by simp, fun _ hx => Or.inr hx, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := exists_card_uncovered_le S hT hν hF hMass
    let S' := S.filter (fun x => x - z ∉ T)
    have hν' : IsFractionalTranslativeCover (S' : Set E) T ν :=
      fun x hx => hν x (Finset.mem_filter.mp hx).1
    obtain ⟨C, R, hC, hcover, hR⟩ := ih S' hν'
    refine ⟨insert z C, R, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hC), ?_, ?_⟩
    · intro x hx
      by_cases ht : x - z ∈ T
      · exact Or.inl (Set.mem_add.mpr ⟨z, Finset.mem_insert_self _ _, x - z, ht, by abel⟩)
      · rcases hcover (show x ∈ S' from Finset.mem_filter.mpr ⟨hx, ht⟩) with hc | hr
        · exact Or.inl (add_subset_add_right (Finset.subset_insert _ _) hc)
        · exact Or.inr hr
    · calc
        (R.card : ℝ) ≤ (S'.card : ℝ) * (1 - 1 / F) ^ k := hR
        _ ≤ ((S.card : ℝ) * (1 - 1 / F)) * (1 - 1 / F) ^ k :=
          mul_le_mul_of_nonneg_right hz (pow_nonneg hq _)
        _ = S.card * (1 - 1 / F) ^ (k + 1) := by rw [pow_succ']; ring

/-- **Greedy covering bound for a finite set and a measurable tile.**

This generalizes [Gorodzha, Lemma 2](https://arxiv.org/html/2609.23913v1#S4) from
compact Euclidean tiles to measurable tiles in an additive commutative group with
measurable subtraction. The ceiling is nonnegative since the finite set is nonempty. -/
theorem translativeCoveringNumber_le_greedy (S : Finset E) (hS : S.Nonempty)
    {T : Set E} (hT : MeasurableSet T) {ν : Measure E}
    (hν : IsFractionalTranslativeCover (S : Set E) T ν)
    {F : ℝ} (hF : 1 < F) (hMass : ν univ ≤ ENNReal.ofReal F) :
    translativeCoveringNumber (S : Set E) T ≤ (1 + ⌈F * Real.log (S.card : ℝ)⌉₊ : ℕ) := by
  classical
  let k := ⌈F * Real.log (S.card : ℝ)⌉₊
  let q : ℝ := 1 - 1 / F
  have hF0 : 0 < F := zero_lt_one.trans hF
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hF0).mpr hF.le)
  obtain ⟨C, R, hC, hcover, hR⟩ := exists_greedy_centers S hT hν hF hMass k
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hceil : Real.log (S.card : ℝ) ≤ (k : ℝ) / F := by
    apply (le_div_iff₀ hF0).mpr
    rw [mul_comm]
    exact Nat.le_ceil _
  have hpow : q ^ k ≤ Real.exp (-(k : ℝ) / F) := calc
    q ^ k ≤ Real.exp (-(1 / F)) ^ k :=
      pow_le_pow_left₀ hq (by
        simpa [q, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / F))) _
    _ = Real.exp (-(k : ℝ) / F) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have hRone : (R.card : ℝ) ≤ 1 := calc
    (R.card : ℝ) ≤ S.card * q ^ k := hR
    _ ≤ S.card * Real.exp (-(k : ℝ) / F) := mul_le_mul_of_nonneg_left hpow hS0.le
    _ ≤ 1 := by
      conv_lhs => rw [← Real.exp_log hS0, ← Real.exp_add]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [hceil])
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    by_contra ht
    simpa [Set.not_nonempty_iff_eq_empty.mp ht] using hν x hx
  obtain ⟨t, ht⟩ := hTne
  let D := C ∪ R.image (fun x => x - t)
  have hDcard : D.card ≤ 1 + k := by
    calc
      D.card ≤ C.card + (R.image (fun x => x - t)).card := Finset.card_union_le _ _
      _ ≤ k + R.card := Nat.add_le_add hC Finset.card_image_le
      _ ≤ 1 + k := by
        rw [add_comm]
        exact Nat.add_le_add_right (by exact_mod_cast hRone) k
  have hD : IsTranslativeCover (S : Set E) T (D : Set E) := by
    intro x hx
    rcases hcover hx with hc | hr
    · exact add_subset_add_right (Finset.subset_union_left) hc
    · refine Set.mem_add.mpr ⟨x - t, ?_, t, ht, sub_add_cancel x t⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)
  calc
    translativeCoveringNumber (S : Set E) T ≤ (D : Set E).encard :=
      translativeCoveringNumber_le_encard hD
    _ ≤ (1 + k : ℕ) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hDcard

end

end Hadwiger
