/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.Bounds
public import LeanPool.FonDerFlaass.MultipleOfThree.CoordPart
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreParity
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreZ

/-!
# The shifted shadow functional

Write N = 3t + 2s and L = t + s.  The center for the outdegree
penalty is L, whereas the coefficient of the arc count in the
odd - triple expression is t.  The normalization here is three times
the shadow functional before the constant s(s - 1) is added.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
/-- Three times the shifted shadow functional. -/
def shiftedH3 (G : V → V → Prop) (S : Finset V) (t s : ℤ) : ℤ :=
  h3 G S (t + s) + 6 * (t + s) * ((t + s) ^ 2 - t ^ 2)

open scoped Classical in
theorem shiftedH3_parity {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℤ) (hs : (S.card : ℤ) = 3 * t + 2 * s) :
    2 * shiftedH3 G S t s =
      6 * t * arcs G S - coreOdd6 (adj G) S - 6 * t ^ 2 * ((S.card : ℤ) - t) := by
  rw [shiftedH3, h3, coreOdd6_eq (adj_symm0 ho), core_adj_arcs ho, hs]
  ring

open scoped Classical in
theorem shiftedH3_count {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℤ) (hs : (S.card : ℤ) = 3 * t + 2 * s) :
    6 * ((globalFDF G S).card : ℤ) =
      shiftedH3 G S t s - 3 * deficit G S (t + s) +
      6 * (t + s) * t ^ 2 + 3 * (3 * t + 2 * s) * ((t + s) ^ 2 - (t + s)) := by
  have hc := globalSum3_eq S G ho
  rw [globalCount_eq] at hc
  rw [hc, shiftedH3, h3, globalDeficit_eq, hs]
  ring

open scoped Classical in
theorem shiftedH3_exact {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℕ) (hs : S.card = 3 * t + 2 * s) (hr : s = 1 ∨ s = 2) :
    6 * ((globalFDF G S).card : ℤ) - 3 * (fdfExactBound2 S.card : ℤ) =
      shiftedH3 G S t s + 3 * (s : ℤ) * (s - 1) - 3 * deficit G S ((t : ℤ) + s) := by
  rw [shiftedH3_count ho S t s (by omega), hs]
  rcases hr with rfl | rfl
  · rw [cast_fdfExactBound2_mul3_add2]
    push_cast
    ring
  · rw [show 3 * t + 2 * 2 = 3 * (t + 1) + 1 by omega, cast_fdfExactBound2_mul3_add1]
    push_cast
    ring

open scoped Classical in
/-- A non-flat shadow admits a strictly improving copy in at least one direction. -/
theorem shiftedH3_improving_copy {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℤ) (hn : ¬coordFlat G S) :
    ∃ x ∈ S, ∃ y ∈ S,
      shiftedH3 G S t s < shiftedH3 (coordRemap G (coordCopy x y)) S t s := by
  by_contra! h
  apply hn
  apply coord_best_flat S (t + s) ho
  intro x hx y hy
  exact le_of_add_le_add_right (h x hx y hy)

open scoped Classical in
/-- Contribution of one vertex in a part of size q to the flat shadow sum. -/
def shiftedPart (t s q : ℤ) : ℤ := (3 * t + 2 * s - q) * (q - s)

open scoped Classical in
private theorem shiftedPart_mono (t s a b : ℤ)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hab : a ≤ b) (hb : b ≤ t) :
    shiftedPart t s a ≤ shiftedPart t s b := by
  unfold shiftedPart
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 3 * t + 3 * s - a - b by omega)]

open scoped Classical in
theorem shiftedH3_flat_eq {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℤ) (hs : (S.card : ℤ) = 3 * t + 2 * s) (hf : coordFlat G S) :
    shiftedH3 G S t s =
      (∑ x ∈ S, shiftedPart t s ((coordClass G S x).card : ℤ)) - 6 * (t + s) * t ^ 2 := by
  have hsum : (∑ x ∈ S, shiftedPart t s ((coordClass G S x).card : ℤ)) =
      (3 * t + s) * links G S S - squares (adj G) S := by
    calc
      _ = ∑ x ∈ S, ((3 * t + s) * deg (adj G) S x - (deg (adj G) S x) ^ 2) := by
        refine sum_congr rfl fun x _ => ?_
        rw [coord_class_card, hs, shiftedPart]
        ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum]; rfl
  rw [hsum, shiftedH3, h3, coord_flat_tri G S hf, links_diag ho, hs]
  ring

open scoped Classical in
/-- A single estimate bounds the flat shadow and detects strictness when
a class above the threshold has no companion at the threshold. -/
theorem shiftedH3_flat_bounds {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℤ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hN : (S.card : ℤ) = 3 * t + 2 * s) (hf : coordFlat G S) (hn : ¬hasCore G S t) :
    shiftedH3 G S t s ≤ 0 ∧
    (0 < t → 0 < s →
      (∀ x ∈ S, t < ((coordClass G S x).card : ℤ) →
        ∀ y ∈ S \ coordClass G S x, ((coordClass G S y).card : ℤ) < t) →
      shiftedH3 G S t s < 0) := by
  rw [shiftedH3_flat_eq ho S t s hN hf, sub_nonpos, sub_neg]
  let q := fun x => ((coordClass G S x).card : ℤ)
  let g := fun x => shiftedPart t s (q x)
  change (∑ x ∈ S, g x) ≤ 6 * (t + s) * t ^ 2 ∧ (_ → _ → _ → (∑ x ∈ S, g x) < 6 * (t + s) * t ^ 2)
  have cap (W : Finset V) (x : ℤ) (hx : x ≤ t) (hh : ∀ y ∈ W, q y ≤ x) :
      (∑ y ∈ W, g y) ≤ (W.card : ℤ) * shiftedPart t s x := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => shiftedPart_mono t s _ _ ht hs (hh y hy) hx
  have part (x : V) (hx : x ∈ S) :
      (∑ y ∈ coordClass G S x, g y) = q x * shiftedPart t s (q x) := by
    calc
      _ = ∑ _y ∈ coordClass G S x, shiftedPart t s (q x) :=
        sum_congr rfl fun y hy => by simp only [g, q, coord_class_eq hf hx hy]
      _ = _ := by simp [q]
  by_cases h : ∀ x ∈ S, q x ≤ t
  · have hu := cap S t le_rfl h
    rw [hN] at hu
    have hp := mul_nonneg (mul_nonneg (add_nonneg ht hs) hs) (show 0 ≤ t + 2 * s by omega)
    unfold shiftedPart at hu
    refine ⟨by linarith only [hp, hu], ?_⟩
    intro ht' hs' _
    have hp' := mul_pos (mul_pos (add_pos ht' hs') hs') (show 0 < t + 2 * s by omega)
    linarith only [hu, hp']
  simp only [not_forall, not_le] at h
  obtain ⟨x, hx, hxlarge⟩ := h
  let X := coordClass G S x
  let W := S \ X
  let a := q x
  have ha : t < a := hxlarge
  have hxS : X ⊆ S := filter_subset _ _
  have hXW : Disjoint X W := sdiff_disjoint.symm
  have huX : X ∪ W = S := union_sdiff_of_subset hxS
  have hw : (W.card : ℤ) = 3 * t + 2 * s - a := by
    have hc := card_union_of_disjoint hXW
    rw [huX] at hc
    change (W.card : ℤ) = 3 * t + 2 * s - X.card
    omega
  have hW : ∀ y ∈ W, q y ≤ t := fun y hy => coord_class_small hf hn hx hxlarge hy
  have hsplit : (∑ u ∈ S, g u) = a * shiftedPart t s a + ∑ u ∈ W, g u := by
    have hh := sum_union (f:=g) hXW
    have hX : (∑ u ∈ X, g u) = a * shiftedPart t s a := part x hx
    rw [huX, hX] at hh
    exact hh
  rw [hsplit]
  by_cases small : a ≤ t + 2 * s
  · have hu := cap W t le_rfl hW
    rw [hw] at hu
    have hp := mul_nonneg
      (mul_nonneg (show 0 ≤ a + s by omega) (show 0 ≤ 2 * s + t - a by omega))
      (show 0 ≤ 2 * s + 2 * t - a by omega)
    unfold shiftedPart at hu ⊢
    refine ⟨by linarith only [hp, hu], ?_⟩
    intro ht' hs' hstrict
    have upper := cap W (t - 1) (by omega) (fun y hy => by
      have h : q y < t := hstrict x hx hxlarge y hy
      omega)
    have inc : shiftedPart t s (t - 1) < shiftedPart t s t := by
      unfold shiftedPart
      linarith only [ht', hs']
    have strict := upper.trans_lt (mul_lt_mul_of_pos_left inc (by omega))
    rw [hw] at strict
    unfold shiftedPart at strict
    linarith only [hp, strict]
  by_cases H : ∀ y ∈ W, q y ≤ 2 * t + 2 * s - a
  · have hu := cap W (2 * t + 2 * s - a) (by omega) H
    rw [hw] at hu
    have hp := mul_nonneg
      (mul_nonneg ht (show 0 ≤ a + s by omega)) (show 0 ≤ a - t - 2 * s by omega)
    unfold shiftedPart at hu ⊢
    refine ⟨by linarith only [hp, hu], ?_⟩
    intro ht' hs' _
    have hp' := mul_pos (mul_pos ht' (show 0 < a + s by omega)) (show 0 < a - t - 2 * s by omega)
    linarith only [hp', hu]
  simp only [not_forall, not_le] at H
  obtain ⟨y, hy, hybig⟩ := H
  let Y := coordClass G S y
  let T := W \ Y
  let b := q y
  let c := (T.card : ℤ)
  have hyS := (mem_sdiff.mp hy).1
  have hyW : Y ⊆ W := coord_class_out hf hx hy
  have hdY : Disjoint Y T := sdiff_disjoint.symm
  have huY : Y ∪ T = W := union_sdiff_of_subset hyW
  have hb : b ≤ t := hW y hy
  have hb' : 2 * t + 2 * s - a < b := hybig
  have hc : c = 3 * t + 2 * s - a - b := by
    have hcard := card_union_of_disjoint hdY
    rw [huY] at hcard
    change (T.card : ℤ) = 3 * t + 2 * s - a - Y.card
    omega
  have hT : ∀ z ∈ T, q z ≤ c := by
    intro z hz
    obtain ⟨hzW, hzY⟩ := mem_sdiff.mp hz
    have h1 : coordClass G S z ⊆ W := coord_class_out hf hx hzW
    have h2 : coordClass G S z ⊆ S \ Y :=
      coord_class_out hf hyS (mem_sdiff.mpr ⟨(mem_sdiff.mp hzW).1, hzY⟩)
    have h3' : coordClass G S z ⊆ T :=
      fun v hv => mem_sdiff.mpr ⟨h1 hv, (mem_sdiff.mp (h2 hv)).2⟩
    exact Int.ofNat_le.mpr (card_le_card h3')
  have hsplit' : (∑ u ∈ W, g u) = b * shiftedPart t s b + ∑ u ∈ T, g u := by
    have hh := sum_union (f:=g) hdY
    have hY : (∑ u ∈ Y, g u) = b * shiftedPart t s b := part y hyS
    rw [huY, hY] at hh
    exact hh
  rw [hsplit']
  have hu : (∑ u ∈ T, g u) ≤ c * shiftedPart t s c := cap T c (by omega) hT
  rw [hc] at hu
  have hp := mul_nonneg
    (mul_nonneg (show 0 ≤ a - t by omega) (show 0 ≤ t - b by omega))
    (show 0 ≤ a + b - 2 * t - 2 * s by omega)
  unfold shiftedPart at hu ⊢
  refine ⟨by linarith only [hp, hu], ?_⟩
  intro _ _ hstrict
  have hbt : b < t := hstrict x hx hxlarge y hy
  have hp' := mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hbt)) (show 0 < a + b - 2 * t - 2
    * s by omega)
  linarith only [hp', hu]

open scoped Classical in
/-- On a complete multipartite shadow, absence of a positive core suffices. -/
theorem shiftedH3_flat_nonpos {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℤ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hN : (S.card : ℤ) = 3 * t + 2 * s) (hf : coordFlat G S) (hn : ¬hasCore G S t) :
    shiftedH3 G S t s ≤ 0 :=
  (shiftedH3_flat_bounds ho S t s ht hs hN hf hn).1

end FonDerFlaassV2
