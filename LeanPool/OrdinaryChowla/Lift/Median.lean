/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Graph
public import Mathlib.Data.Finset.Max

/-! # Median concentration from a four-step reachability bound -/

@[expose] public section

namespace Chowla.Lift

open Finset

variable {α : Type*} {U V : Finset α} {E : Edges α} {τ : ℝ}

/-- A labelled step whose endpoints are both in the specified graph. -/
def Link (E : Edges α) (V : Finset α) (x y : α) : Prop :=
  x ∈ V ∧ y ∈ V ∧ (E x y).Nonempty

/-- The part of the four-step lemma used at the last scale. Here τ is measured
in vertices, before dividing by the ambient length. -/
def Reaches (E : Edges α) (V U : Finset α) (τ : ℝ) : Prop :=
  ∀ S ⊆ U, ∀ T ⊆ U, τ ≤ S.card → τ ≤ T.card →
    ∃ x ∈ S, ∃ a b c y, y ∈ T ∧ Link E V x a ∧ Link E V a b ∧
      Link E V b c ∧ Link E V c y

/-- A weak median, allowing either strict tail to have tied boundary values. -/
theorem median (f : α → ℝ) (hτ : 0 < τ) (hU : 2 * τ ≤ U.card) :
    ∃ u : ℝ, τ ≤ ((U.filter (fun x => f x ≤ u)).card : ℝ) ∧
      τ ≤ ((U.filter (fun x => u ≤ f x)).card : ℝ) := by
  classical
  let L (u : ℝ) := U.filter fun x => f x ≤ u
  let A := U.filter fun x => τ ≤ ((L (f x)).card : ℝ)
  have hu0 : (0 : ℝ) < U.card := by linarith
  obtain ⟨m, hm, hmax⟩ := exists_max_image U f (card_pos.mp (by exact_mod_cast hu0))
  have hlm : L (f m) = U := filter_true_of_mem hmax
  have hA : A.Nonempty := ⟨m, mem_filter.mpr ⟨hm, by rw [hlm]; linarith⟩⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_image A f hA
  refine ⟨f x, (mem_filter.mp hx).2, ?_⟩
  let B := U.filter fun y => f y < f x
  have hb : (B.card : ℝ) < τ := by
    by_contra! hle
    have hc : 0 < B.card := by exact_mod_cast hτ.trans_le hle
    obtain ⟨y, hy, hmy⟩ := exists_max_image B f (card_pos.mp hc)
    have hsub : B ⊆ L (f y) := fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1, hmy _ hz⟩
    have hya : y ∈ A := mem_filter.mpr
      ⟨(mem_filter.mp hy).1, hle.trans (Nat.cast_le.mpr (card_le_card hsub))⟩
    exact (mem_filter.mp hy).2.not_ge (hmin _ hya)
  let C := U.filter fun y => f x ≤ f y
  have hsub : U ⊆ B ∪ C := by
    intro y hy
    rcases lt_or_ge (f y) (f x) with hl | hl
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy, hl⟩)
  have hc : (U.card : ℝ) ≤ B.card + (C.card : ℝ) :=
    by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change τ ≤ (C.card : ℝ)
  linarith

/-- A one-step inequality for either sign of a displacement from the center. -/
def Propagates (E : Edges α) (V : Finset α) (f : α → ℝ) (u : ℝ)
    (r : ℕ → ℝ) : Prop :=
  ∀ ⦃x y⦄, Link E V x y → ∀ s : ℝ, |s| = 1 → ∀ i : ℕ,
    s * (f x - u) ≤ r i → s * (f y - u) ≤ r (i + 1)

theorem Reaches.tail_bound (h : Reaches E V U τ) {f : α → ℝ} {u s : ℝ} {r : ℕ → ℝ}
    (hp : Propagates E V f u r) (hr : 0 ≤ r 0) (hs : |s| = 1)
    (hS : τ ≤ ((U.filter fun x => s * (f x - u) ≤ 0).card : ℝ)) :
    ((U.filter fun y => r 4 < s * (f y - u)).card : ℝ) < τ := by
  by_contra! ht
  obtain ⟨x, hx, a, b, c, y, hy, h1, h2, h3, h4⟩ :=
    h _ (filter_subset _ _) _ (filter_subset _ _) hS ht
  have ha := hp h1 s hs 0 ((mem_filter.mp hx).2.trans hr)
  have hb := hp h2 s hs 1 ha
  have hc := hp h3 s hs 2 hb
  exact (mem_filter.mp hy).2.not_ge (hp h4 s hs 3 hc)

theorem Reaches.concentrate (h : Reaches E V U τ) {f : α → ℝ}
    {r : ℝ → ℕ → ℝ} (hp : ∀ u, Propagates E V f u (r u))
    (hr : ∀ u, 0 ≤ r u 0) (hτ : 0 < τ) (hU : 2 * τ ≤ U.card) :
    ∃ u : ℝ, (U.card : ℝ) - 2 * τ ≤ ((U.filter fun x => |f x - u| ≤ r u 4).card : ℝ) := by
  classical
  obtain ⟨u, hl, hh⟩ := median f hτ hU
  let A := U.filter fun x => r u 4 < 1 * (f x - u)
  let B := U.filter fun x => r u 4 < (-1) * (f x - u)
  let S := U.filter fun x => |f x - u| ≤ r u 4
  have ha : (A.card : ℝ) < τ := h.tail_bound (hp u) (hr u) (s := 1) (by norm_num)
    (by simpa [sub_nonpos] using hl)
  have hb : (B.card : ℝ) < τ := h.tail_bound (hp u) (hr u) (s := -1) (by norm_num)
    (by simpa [sub_nonpos] using hh)
  have hsub : U ⊆ S ∪ (A ∪ B) := by
    intro x hx
    by_cases hab : |f x - u| ≤ r u 4
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hab⟩)
    rw [abs_le] at hab
    push Not at hab
    apply mem_union_right
    rcases le_or_gt (-(r u 4)) (f x - u) with hle | hlt
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, by simpa using hab hle⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, by linarith⟩)
  have hc : (U.card : ℝ) ≤ S.card + (A.card + (B.card : ℝ)) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  exact ⟨u, by change (U.card : ℝ) - 2 * τ ≤ (S.card : ℝ); linarith⟩

end Chowla.Lift
