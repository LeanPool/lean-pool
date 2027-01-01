/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.RationalSlopes

/-!
# One common rectangle for all restricted projections

The selection proof weights a sampled neighbourhood by its incident
edge count and penalises its bad pairs. This avoids padding either side,
or an initial pruning step.
-/

@[expose] public section

namespace Slopes.Dense

open Finset
noncomputable section

open Classical in
/-- A finite set of rational coordinates on one side of a bipartite graph. -/
abbrev Side := Finset ℚ

open Classical in
/-- First coordinates adjacent to y among the allowed first coordinates X. -/
def rows (E : Points) (X : Side) (y : ℚ) := X.filter (fun x ↦ (x, y) ∈ E)
open Classical in
/-- Second coordinates adjacent to x among the allowed second coordinates Y. -/
def cols (E : Points) (Y : Side) (x : ℚ) := Y.filter (fun y ↦ (x, y) ∈ E)
open Classical in
/-- Common neighbors of x and u among the allowed second coordinates Y. -/
def both (E : Points) (Y : Side) (x u : ℚ) :=
  Y.filter (fun y ↦ (x, y) ∈ E ∧ (u, y) ∈ E)
open Classical in
/-- The part of the graph supported on the rectangle X × Y. -/
def rect (E : Points) (X Y : Side) := (X ×ˢ Y).filter (· ∈ E)

variable {E : Points} {X Y : Side} {p N : ℝ}

open Classical in
lemma rect_sub (E : Points) (X Y : Side) : rect E X Y ⊆ X ×ˢ Y := filter_subset _ _
open Classical in
lemma rect_sub_E (E : Points) (X Y : Side) : rect E X Y ⊆ E := fun _ h ↦ (mem_filter.mp h).2
open Classical in
lemma rect_full (h : E ⊆ X ×ˢ Y) : rect E X Y = E :=
  Subset.antisymm (rect_sub_E ..) (fun _ ha ↦ mem_filter.mpr ⟨h ha, ha⟩)

open Classical in
lemma rect_cols (E : Points) (X Y : Side) :
    ((rect E X Y).card : ℝ) = ∑ x ∈ X, ((cols E Y x).card : ℝ) := by
  unfold rect cols
  rw [card_filter, sum_product]
  push_cast
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

open Classical in
lemma rect_rows (E : Points) (X Y : Side) :
    ((rect E X Y).card : ℝ) = ∑ y ∈ Y, ((rows E X y).card : ℝ) := by
  unfold rect rows
  rw [card_filter, sum_product_right]
  push_cast
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

open Classical in
lemma second_moment (hX : (X.card : ℝ) ≤ N) (hE : E ⊆ X ×ˢ Y)
    (ht : 2 * p * N ^ 2 ≤ E.card) (hp : 0 < p) (hn : 0 < N) :
    4 * p ^ 2 * N ^ 3 ≤ ∑ y ∈ Y, ((rect E (rows E X y) Y).card : ℝ) := by
  let d (x : ℚ) := ((cols E Y x).card : ℝ)
  have hs : ∑ x ∈ X, d x = (E.card : ℝ) := (rect_cols E X Y).symm.trans
    (by rw [rect_full hE])
  have hv := sum_le_sum (s := X) (f := fun x ↦ 4 * p * N * d x - 4 * p ^ 2 * N ^ 2)
    (g := fun x ↦ d x * d x) (fun x _ ↦ by nlinarith [sq_nonneg (d x - 2 * p * N)])
  rw [sum_sub_distrib, ← mul_sum, hs, sum_const, nsmul_eq_mul] at hv
  have hw : 4 * p ^ 2 * N ^ 3 ≤ ∑ x ∈ X, d x * d x := by
    apply le_trans _ hv
    linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 4 * p * N by positivity),
      mul_le_mul_of_nonneg_right hX (show 0 ≤ 4 * p ^ 2 * N ^ 2 by positivity)]
  apply hw.trans_eq
  simp only [rect_cols, rows, sum_filter]
  rw [sum_comm (s := Y)]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

open Classical in
/-- Whether the ordered pair of first coordinates has fewer than b common neighbors. -/
def poor (E : Points) (Y : Side) (b : ℝ) (x u : ℚ) : Prop :=
  ((both E Y x u).card : ℝ) < b

open Classical in
/-- The number of ordered pairs in S with fewer than b common neighbors in Y. -/
def loss (E : Points) (Y S : Side) (b : ℝ) :=
  ∑ x ∈ S, ((S.filter (poor E Y b x)).card : ℝ)

open Classical in
lemma loss_sum (E : Points) (X Y : Side) (b : ℝ) :
    ∑ y ∈ Y, loss E Y (rows E X y) b =
    ∑ x ∈ X, ∑ u ∈ X, if poor E Y b x u then ((both E Y x u).card : ℝ) else 0 := by
  simp only [loss, rows, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  have hh (y : ℚ) :
      (if (x, y) ∈ E then
        (((X.filter (fun u ↦ (u, y) ∈ E)).filter (poor E Y b x)).card : ℝ) else 0) =
      ∑ u ∈ X, if poor E Y b x u then
        (if (x, y) ∈ E ∧ (u, y) ∈ E then (1 : ℝ) else 0) else 0 := by
    rw [← sum_boole, sum_filter]
    by_cases hm : (x, y) ∈ E
    · rw [ite_eq_left hm]
      exact sum_congr rfl fun u _ ↦ by by_cases h : (u, y) ∈ E <;> simp [h, hm]
    · simp [hm]
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases hp : poor E Y b x u
  · simp only [hp, ite_true, sum_boole, both]
  · simp [hp]

open Classical in
lemma choose_rows (hX : (X.card : ℝ) ≤ N) (hY : (Y.card : ℝ) ≤ N)
    (hE : E ⊆ X ×ˢ Y) (ht : 2 * p * N ^ 2 ≤ E.card) (hp : 0 < p) (hn : 0 < N) :
    ∃ S ⊆ X, 3 * p ^ 4 * N ^ 2 ≤ p ^ 2 * (rect E S Y).card - loss E Y S (p ^ 4 * N) := by
  have hy : Y.Nonempty := by
    have he : 0 < E.card := by
      exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2 * p * N ^ 2) ht)
    obtain ⟨a, ha⟩ := card_pos.mp he
    exact ⟨a.2, (mem_product.mp (hE ha)).2⟩
  have hs := second_moment hX hE ht hp hn
  have hl : (∑ y ∈ Y, loss E Y (rows E X y) (p ^ 4 * N)) ≤ p ^ 4 * N ^ 3 := by
    rw [loss_sum]
    calc
      _ ≤ ∑ _x ∈ X, ∑ _u ∈ X, p ^ 4 * N := by
        refine sum_le_sum fun x _ ↦ sum_le_sum fun u _ ↦ ?_
        split
        · exact le_of_lt (show ((both E Y x u).card : ℝ) < p ^ 4 * N from ‹poor E Y (p ^ 4 *
          N) x u›)
        · positivity
      _ = (X.card : ℝ) * (X.card * (p ^ 4 * N)) := by simp [nsmul_eq_mul]
      _ ≤ N * (N * (p ^ 4 * N)) := by gcongr
      _ = _ := by ring
  have hsum : (∑ _y ∈ Y, 3 * p ^ 4 * N ^ 2) ≤
      ∑ y ∈ Y, (p ^ 2 * (rect E (rows E X y) Y).card - loss E Y (rows E X y) (p ^ 4 * N)) := by
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg p),
      mul_le_mul_of_nonneg_right hY (show 0 ≤ 3 * p ^ 4 * N ^ 2 by positivity)]
  obtain ⟨y, _, h⟩ := exists_le_of_sum_le hy hsum
  exact ⟨rows E X y, filter_subset _ _, h⟩

open Classical in
lemma prune_rows {S : Side} (hY : (Y.card : ℝ) ≤ N)
    (hS : 3 * p ^ 4 * N ^ 2 ≤ p ^ 2 * (rect E S Y).card - loss E Y S (p ^ 4 * N))
    (hp : 0 < p) :
    ∃ U ⊆ S, 3 * p ^ 2 * N ^ 2 ≤ (rect E U Y).card ∧
      ∀ x ∈ U, ((S.filter (poor E Y (p ^ 4 * N) x)).card : ℝ) ≤ p ^ 2 * N := by
  let keep (x : ℚ) := ((S.filter (poor E Y (p ^ 4 * N) x)).card : ℝ) ≤ p ^ 2 * N
  refine ⟨S.filter keep, filter_subset _ _, ?_, fun _ h ↦ (mem_filter.mp h).2⟩
  rw [rect_cols] at hS ⊢
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [sum_filter, mul_sum, show p ^ 2 * (3 * p ^ 2 * N ^ 2) = 3 * p ^ 4 * N ^ 2 by ring]
  apply hS.trans
  rw [mul_sum, loss, ← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  by_cases hk : keep x
  · rw [ite_eq_left hk]
    exact sub_le_self _ (Nat.cast_nonneg _)
  · rw [ite_eq_right hk, mul_zero, sub_nonpos]
    have hle : ((cols E Y x).card : ℝ) ≤ N := le_trans
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hY
    exact (mul_le_mul_of_nonneg_left hle (sq_nonneg p)).trans (le_of_not_ge hk)

open Classical in
lemma prune_cols {U : Side} (hY : (Y.card : ℝ) ≤ N)
    (hU : 3 * p ^ 2 * N ^ 2 ≤ (rect E U Y).card) (hn : 0 < N) :
    ∃ A ⊆ Y, p ^ 2 * N ^ 2 ≤ (rect E U A).card ∧
      ∀ y ∈ A, 2 * p ^ 2 * N ≤ ((rows E U y).card : ℝ) := by
  let keep (y : ℚ) := 2 * p ^ 2 * N ≤ ((rows E U y).card : ℝ)
  refine ⟨Y.filter keep, filter_subset _ _, ?_, fun _ h ↦ (mem_filter.mp h).2⟩
  rw [rect_rows] at hU ⊢
  have ht : (∑ y ∈ Y with ¬keep y, ((rows E U y).card : ℝ)) ≤ 2 * p ^ 2 * N ^ 2 := by
    calc
      _ ≤ ∑ _y ∈ Y with ¬keep _y, 2 * p ^ 2 * N := sum_le_sum
          (fun _ h ↦ le_of_not_ge (mem_filter.mp h).2)
      _ ≤ N * (2 * p ^ 2 * N) := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hY
      _ = _ := by ring
  linarith [sum_filter_add_sum_filter_not Y keep (fun y ↦ ((rows E U y).card : ℝ))]

open Classical in
/-- Intermediates for paths x-v-u-y, in the order (u,v). -/
def paths (E : Points) (X Y : Side) (x y : ℚ) :=
  (X ×ˢ Y).filter (fun z ↦ (x, z.2) ∈ E ∧ (z.1, z.2) ∈ E ∧ (z.1, y) ∈ E)

open Classical in
lemma paths_count (E : Points) (X Y : Side) (x y : ℚ) :
    ((paths E X Y x y).card : ℝ) =
      ∑ u ∈ rows E X y, ((both E Y x u).card : ℝ) := by
  rw [paths, card_filter, sum_product, rows, sum_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro u _
  by_cases hy : (u, y) ∈ E
  · simp [both, hy]
  · simp [hy]

open Classical in
theorem dense (hX : (X.card : ℝ) ≤ N) (hY : (Y.card : ℝ) ≤ N)
    (hE : E ⊆ X ×ˢ Y) (ht : 2 * p * N ^ 2 ≤ E.card) (hp : 0 < p) (hn : 0 < N) :
    ∃ U ⊆ X, ∃ A ⊆ Y, p ^ 2 * N ^ 2 ≤ (rect E U A).card ∧
      ∀ x ∈ U, ∀ y ∈ A, p ^ 6 * N ^ 2 ≤ ((paths E U Y x y).card : ℝ) := by
  obtain ⟨S, hS, h⟩ := choose_rows hX hY hE ht hp hn
  obtain ⟨U, hU, hu, hb⟩ := prune_rows hY h hp
  obtain ⟨A, hA, ha, hg⟩ := prune_cols hY hu hn
  refine ⟨U, hU.trans hS, A, hA, ha, ?_⟩
  intro x hx y hy
  rw [paths_count]
  let B := rows E U y
  let bad := poor E Y (p ^ 4 * N) x
  have hc : ((B.filter bad).card : ℝ) ≤ p ^ 2 * N := by
    apply le_trans _ (hb x hx)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u hu
    exact mem_filter.mpr ⟨hU (mem_filter.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩
  have hv : p ^ 2 * N ≤ ((B.filter (fun u ↦ ¬bad u)).card : ℝ) := by
    have ht : ((B.filter bad).card : ℝ) + (B.filter (fun u ↦ ¬bad u)).card = B.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := B) bad
    have hz : 2 * p ^ 2 * N ≤ (B.card : ℝ) := hg y hy
    linarith
  calc
    _ = (p ^ 2 * N) * (p ^ 4 * N) := by ring
    _ ≤ (∑ u ∈ B with ¬bad u, p ^ 4 * N) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hv (by positivity)
    _ ≤ _ := by
      rw [sum_filter]
      apply sum_le_sum
      intro u _
      split
      · exact le_of_not_gt ‹¬bad u›
      · positivity

open Classical in
lemma triples {r : ℚ} {U A : Side} (hr : r ≠ 0) (hn : 0 < N)
    (h : ∀ x ∈ U, ∀ y ∈ A, p ^ 6 * N ^ 2 ≤ ((paths E U Y x y).card : ℝ))
    (hle : ((proj r E).card : ℝ) ≤ N) :
    ((proj r (U ×ˢ A)).card : ℝ) * p ^ 6 ≤ N := by
  let D := proj r (U ×ˢ A)
  let T := proj r E
  have hw (v : ↥D) : ∃ x ∈ U, ∃ y ∈ A, x + r * y = v.val := by
    obtain ⟨⟨x, y⟩, hz, hv⟩ := mem_image.mp v.property
    exact ⟨x, (mem_product.mp hz).1, y, (mem_product.mp hz).2, hv⟩
  choose x hx y hy he using hw
  let S := (univ : Finset ↥D).sigma (fun d ↦ paths E U Y (x d) (y d))
  let f (z : Σ _ : ↥D, ℚ × ℚ) :=
    (x z.1 + r * z.2.2, z.2.1 + r * z.2.2, z.2.1 + r * y z.1)
  have inj : Function.Injective f := by
    rintro ⟨d, u, v⟩ ⟨b, w, t⟩ hf
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    have hb : d = b := by
      apply Subtype.ext
      rw [← he, ← he]
      linarith
    subst b
    have hv : v = t := mul_left_cancel₀ hr (add_left_cancel h1)
    subst t
    have hu := add_right_cancel h2
    subst w
    rfl
  have ht : Set.MapsTo f ↑S ↑(T ×ˢ T ×ˢ T) := by
    rintro ⟨d, u, v⟩ hz
    obtain ⟨h1, h2, h3⟩ := (mem_filter.mp (mem_sigma.mp hz).2).2
    exact mem_product.mpr ⟨mem_image.mpr ⟨_, h1, rfl⟩,
      mem_product.mpr ⟨mem_image.mpr ⟨_, h2, rfl⟩, mem_image.mpr ⟨_, h3, rfl⟩⟩⟩
  have hcard := card_le_card_of_injOn f ht inj.injOn
  rw [card_product, card_product] at hcard
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
  calc
    _ = ∑ _ : ↥D, p ^ 6 * N ^ 2 := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, mul_assoc]
    _ ≤ (S.card : ℝ) := by
      unfold S
      rw [card_sigma, Nat.cast_sum]
      exact sum_le_sum fun d _ ↦ h _ (hx d) _ (hy d)
    _ ≤ (T.card : ℝ) * (T.card * T.card) := by exact_mod_cast hcard
    _ ≤ _ := by rw [sq]; change (T.card : ℝ) ≤ N at hle; gcongr

end
end Slopes.Dense
