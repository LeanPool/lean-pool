/-
Copyright (c) 2026 Yi Taifeng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Taifeng
-/

-- Modified for Lean Pool.

module

public import LeanPool.BolMoufangDistance.Counting
public import LeanPool.BolMoufangDistance.SharpAlgebra
public import Mathlib.Data.Finset.Card

/-!
# The minimum distance between distinct Bol tables
-/

@[expose] public section

namespace BolDistance

private theorem twice_counted_rows {A : Type} (xs : List A) (P : A → Prop) [DecidablePred P]
    (cost : A → Nat) (bound : ∀ a, P a → 2 ≤ cost a) :
    2 * xs.countP (fun a => decide (P a)) ≤ (xs.map cost).foldr Nat.add 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.countP_cons, List.map_cons, List.foldr_cons]
    by_cases ha : P a
    · have := bound a ha
      simp [ha]
      omega
    · simp [ha]
      omega

private theorem row_bound {A : Type} [DecidableEq A] (xs : List A) (enum : IsEnumeration xs)
    (f g : A → A → A) (hf : IsLoop f) (hg : IsLoop g) :
    2 * (xs.toFinset.filter (fun a => xs.any fun b => decide (f a b ≠ g a b))).card ≤
      tableDistance xs f g := by
  rw [enum.1.card_eq_countP]
  apply twice_counted_rows xs _ _
  intro a ha
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp ha
  have hb' : f a b ≠ g a b := of_decide_eq_true hb
  obtain ⟨c, hc, hch⟩ := second_row_discrepancy hf hg hb'
  have sub : ({c, b} : Finset A) ⊆ xs.toFinset.filter (fun y => f a y ≠ g a y) := by
    intro y h
    rcases Finset.mem_insert.mp h with rfl | hh
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (enum.2 _), hch⟩
    · obtain rfl := Finset.mem_singleton.mp hh
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (enum.2 _), hb'⟩
  simpa only [Finset.card_pair hc, enum.1.card_eq_countP] using Finset.card_le_card sub

private theorem dirty_rows_bound {A : Type} [DecidableEq A] (xs : List A) (enum : IsEnumeration xs)
    (f g : A → A → A) (hf : IsLoop f) (hg : IsLoop g) [DecidablePred (DirtyRow f g)] :
    2 * (xs.toFinset.filter (DirtyRow f g)).card ≤ tableDistance xs f g := by
  have he : xs.toFinset.filter (DirtyRow f g) =
      xs.toFinset.filter (fun a => xs.any fun b => decide (f a b ≠ g a b)) := by
    ext a
    simp only [Finset.mem_filter, List.any_eq_true, decide_eq_true_eq, DirtyRow]
    constructor
    · rintro ⟨ha, b, hb⟩
      exact ⟨ha, b, enum.2 b, hb⟩
    · rintro ⟨ha, b, _, hb⟩
      exact ⟨ha, b, hb⟩
  rw [he]
  exact row_bound xs enum f g hf hg

private theorem flip_loop {A : Type} {f : A → A → A} (hf : IsLoop f) :
    IsLoop (fun a b => f b a) := by
  obtain ⟨⟨e, he, he'⟩, hl, hr⟩ := hf
  exact ⟨⟨e, he', he⟩, hr, hl⟩

/-- On a single finite carrier, any two distinct left Bol tables differ in at least
as many entries as the carrier has elements. -/
theorem sharp_left_bound {A : Type} [DecidableEq A] (xs : List A) (f g : A → A → A)
    (enum : IsEnumeration xs) (hf : IsLeftBol f) (hg : IsLeftBol g) (hne : f ≠ g) :
    xs.length ≤ tableDistance xs f g := by
  classical
  let E := xs.toFinset
  let R := E.filter (DirtyRow f g)
  let C := E.filter (DirtyCol f g)
  let goodR := E.filter (fun a => ¬ DirtyRow f g a)
  let goodC := E.filter (fun b => ¬ DirtyCol f g b)
  have memE (x : A) : x ∈ E := List.mem_toFinset.mpr (enum.2 x)
  have rowSize : 2 * R.card ≤ tableDistance xs f g := dirty_rows_bound _ enum _ _ hf.1 hg.1
  have colSize : 2 * C.card ≤ tableDistance xs f g := by
    have := dirty_rows_bound xs enum (fun a b => f b a) (fun a b => g b a)
      (flip_loop hf.1) (flip_loop hg.1)
    rw [tableDistance_transpose] at this
    exact this
  have partR : R.card + goodR.card = xs.length :=
    (Finset.card_filter_add_card_filter_not (DirtyRow f g)).trans
      (List.toFinset_card_of_nodup enum.1)
  have partC : C.card + goodC.card = xs.length :=
    (Finset.card_filter_add_card_filter_not (DirtyCol f g)).trans
      (List.toFinset_card_of_nodup enum.1)
  by_contra! small
  -- For each row a, one clean column is sent to a clean column. Otherwise left
  -- translation injects all clean columns into the smaller set of changed columns.
  have anchor (a : A) : ∃ c, ¬ DirtyCol f g c ∧ ¬ DirtyCol f g (f a c) := by
    by_contra! none
    have emb : goodC.card ≤ C.card := Finset.card_le_card_of_injOn (f a)
      (fun x hx => Finset.mem_filter.mpr ⟨memE _, none x (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h => left_injective hf.1 a h)
    omega
  have dirty : ∃ b, DirtyCol f g b := by
    by_contra! none
    apply hne
    funext x y
    exact Classical.byContradiction (fun ne => none y ⟨x, ne⟩)
  obtain ⟨b, hb⟩ := dirty
  -- For each clean row, find the column in which that row has value b. Pullback
  -- propagation puts this column in C; column cancellation makes the assignment injective.
  choose div hdiv using fun a => left_surjective hf.1 a b
  have emb : goodR.card ≤ C.card := Finset.card_le_card_of_injOn div
    (fun a ha => Finset.mem_filter.mpr ⟨memE _, preimage_dirty_of_clean_anchor hf hg
      (Finset.mem_filter.mp ha).2 (anchor a) (by rw [hdiv]; exact hb)⟩)
    (fun a _ a' _ eq => right_injective hf.1 (div a') (by rw [← eq, hdiv, eq, hdiv]))
  omega

end BolDistance
