/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Height.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Height.Bounds2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Probability.Notation

/-!
# Eligible labels at small mesh

At positive time the labels are eventually positive. The retained padding
grows faster than these labels, and distinct observations remain separated.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem packed_card_scaled_lower {k : ℕ} (h : PackedWedge k) (ε : Positive) :
    1 ≤ Real.sqrt ε.val * (Real.sqrt ε.val * (ε.val * (2 * ((packedSites h ε).card : ℝ)))) := by
  have hcard : (⌈ε.val⁻¹ ^ 2⌉ : ℝ) ≤ ((packedSites h ε).card : ℝ) := by
    exact_mod_cast packedSites_card_lower h ε
  have hε : 0 < ε.val := ε.property
  have hscaled := mul_le_mul_of_nonneg_left ((Int.le_ceil _).trans hcard) (sq_nonneg ε.val)
  have hone : ε.val ^ 2 * ε.val⁻¹ ^ 2 = 1 := by field_simp
  rw [hone] at hscaled
  calc
    1 ≤ ε.val ^ 2 * ((packedSites h ε).card : ℝ) := hscaled
    _ ≤ 2 * (ε.val ^ 2 * ((packedSites h ε).card : ℝ)) := by
      have hnonneg : 0 ≤ ε.val ^ 2 * ((packedSites h ε).card : ℝ) := by positivity
      linarith only [hnonneg]
    _ = (Real.sqrt ε.val * Real.sqrt ε.val) *
        (ε.val * (2 * ((packedSites h ε).card : ℝ))) := by
      rw [Real.mul_self_sqrt hε.le]
      ring
    _ = _ := mul_assoc _ _ _

open Classical in
private theorem packed_label_eventually_in_range {k : ℕ} (h : PackedWedge k) (t : Positive)
    (x a : ℝ) :
    ∀ᶠ ε : Positive in comap Subtype.val (𝓝[>] (0 : ℝ)),
      0 < observationLabel h ε t x a ∧ observationLabel h ε t x a ≤ (packedSites h ε).card := by
  have hlim := packed_label_doubled_scaled_tendsto h t x a
  have hεlim := packed_mesh_tendsto_zero.sqrt
  have hsmall : Tendsto (fun ε : Positive => Real.sqrt ε.val * (t.val + 1))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using hεlim.mul_const (t.val + 1)
  have ht : 0 < t.val := t.property
  have ht' : t.val < t.val + 1 := lt_add_of_pos_right _ zero_lt_one
  filter_upwards [hlim.eventually_const_lt ht, hlim.eventually_lt_const ht',
    hsmall.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)] with ε hpos hupper hε
  have hmesh : 0 < ε.val := ε.property
  have hs := Real.sqrt_pos_of_pos hmesh
  have hlabelPos : (0 : ℝ) < (observationLabel h ε t x a : ℝ) := by
    have hdouble := pos_of_mul_pos_right (pos_of_mul_pos_right hpos hs.le) hmesh.le
    linarith only [hdouble]
  have hlabelUpper : (observationLabel h ε t x a : ℝ) ≤ ((packedSites h ε).card : ℝ) := by
    have hlt : Real.sqrt ε.val * (ε.val * (2 * (observationLabel h ε t x a : ℝ))) <
        Real.sqrt ε.val * (ε.val * (2 * ((packedSites h ε).card : ℝ))) := by
      apply lt_of_mul_lt_mul_left _ hs.le
      exact ((mul_lt_mul_of_pos_left hupper hs).trans hε).trans_le (packed_card_scaled_lower h ε)
    have hdouble := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hlt hs.le) hmesh.le
    linarith only [hdouble]
  exact ⟨by exact_mod_cast hlabelPos, by exact_mod_cast hlabelUpper⟩

open Classical in
private theorem packed_labels_eventually_strict_of_lt {k : ℕ} (h : PackedWedge k) (t : Positive)
    {x x' : ℝ} (hxx' : x < x') (a a' : ℝ) :
    ∀ᶠ ε : Positive in comap Subtype.val (𝓝[>] (0 : ℝ)),
      observationLabel h ε t x' a' < observationLabel h ε t x a := by
  have hpos : 0 < 2 * (x' - x) := mul_pos (by norm_num) (sub_pos.mpr hxx')
  filter_upwards [(packed_label_diff_scaled_tendsto h t x x' a a').eventually_const_lt hpos]
    with ε hdiff
  have hε : 0 < ε.val := ε.property
  have hdouble := pos_of_mul_pos_right hdiff hε.le
  have hlt : (observationLabel h ε t x' a' : ℝ) < (observationLabel h ε t x a : ℝ) := by
    linarith only [hdouble]
  exact_mod_cast hlt

open Classical in
theorem packed_labels_eventually {k m : ℕ} (h : PackedWedge k) (t : Positive)
    (ξ a : Fin m → ℝ) (hξ : Function.Injective ξ) :
    ∀ᶠ ε : Positive in comap Subtype.val (𝓝[>] (0 : ℝ)),
      ∃ labels : Fin m ↪ Fin (packedSites h ε).card,
        ∀ i, ((labels i).val : ℤ) + 1 = observationLabel h ε t (ξ i) (a i) := by
  have horder : ∀ i j : Fin m, ∀ᶠ ε : Positive in comap Subtype.val (𝓝[>] (0 : ℝ)),
      ξ i < ξ j → observationLabel h ε t (ξ j) (a j) < observationLabel h ε t (ξ i) (a i) := by
    intro i j
    by_cases hij : ξ i < ξ j
    · exact (packed_labels_eventually_strict_of_lt h t hij (a i) (a j)).mono fun _ hlt _ => hlt
    · exact Eventually.of_forall fun _ hlt => (hij hlt).elim
  filter_upwards [eventually_all.mpr (fun i : Fin m => packed_label_eventually_in_range h t (ξ i) (a
    i)),
    eventually_all.mpr (fun i => eventually_all.mpr (horder i))] with ε hrange hsep
  let index (i : Fin m) : Fin (packedSites h ε).card :=
    ⟨(observationLabel h ε t (ξ i) (a i) - 1).toNat, by have := hrange i; omega⟩
  have hindex (i : Fin m) : ((index i).val : ℤ) + 1 = observationLabel h ε t (ξ i) (a i) := by
    change ((observationLabel h ε t (ξ i) (a i) - 1).toNat : ℤ) + 1 = _
    have hi := (hrange i).1
    omega
  refine ⟨⟨index, ?_⟩, hindex⟩
  intro i j hij
  have hEq : observationLabel h ε t (ξ i) (a i) = observationLabel h ε t (ξ j) (a j) :=
    (hindex i).symm.trans ((congrArg (fun n => (n.val : ℤ) + 1) hij).trans (hindex j))
  apply hξ
  rcases lt_trichotomy (ξ i) (ξ j) with hlt | heq | hgt
  · exact ((hsep i j hlt).ne hEq.symm).elim
  · exact heq
  · exact ((hsep j i hgt).ne hEq).elim

end KPZDirectedLandscape.TASEP
