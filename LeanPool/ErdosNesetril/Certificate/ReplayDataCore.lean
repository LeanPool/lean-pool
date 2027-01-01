/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.Input
public import Init.Data.List.Nat.TakeDrop
public import Lean

/-! Finite rational row operations shared by the replay certificate and its data modules. -/

@[expose] public section

namespace EN.Certificate.DataOnlyMerge

open EN.Certificate

/-- A finite list of canonical pattern keys paired with exact rational coefficients. -/
abbrev ReplayTerms := List (PatternKey × Rat)

/-- Order the serialized pattern coordinates by a numerical key. At size seven there are no
leaf slots. Otherwise the base-eight code resolves ties. -/
def replayPatternOrderKey (p : PatternKey) : Nat :=
  let high := (p.activeSize * 2097152 + p.mask) * 1024 + p.firstMark * 32 + p.secondMark
  let low := if p.activeSize = 7 then 0
             else p.leaves.toList.foldl (fun out digit => out * 8 + digit) 0
  high * 2097152 + low

/-- Compare two serialized pattern keys in the descending replay order. -/
def replayPatternDescending (p q : PatternKey) : Bool :=
  decide (replayPatternOrderKey q ≤ replayPatternOrderKey p)

/-- Merge two coefficient lists within a step budget. With sorted inputs the merge preserves
their order and combines equal keys. -/
def mergeCollected (le : PatternKey → PatternKey → Bool) : Nat → ReplayTerms → ReplayTerms →
    ReplayTerms
  | 0, u, v => u ++ v
  | _ + 1, [], v => v
  | _ + 1, u, [] => u
  | fuel + 1, a :: u, b :: v =>
    if a.1 = b.1 then (a.1, a.2 + b.2) :: mergeCollected le fuel u v
    else if le a.1 b.1 then a :: mergeCollected le fuel u (b :: v)
    else b :: mergeCollected le fuel (a :: u) v

/-- Merge a schedule of consecutive slices of the two coefficient lists. -/
def mergeCollectedSlices (le : PatternKey → PatternKey → Bool) :
    List (Nat × Nat) → ReplayTerms → ReplayTerms → ReplayTerms
  | [], u, v => u ++ v
  | (a, b) :: more, u, v => mergeCollected le (a + b) (u.take a) (v.take b) ++
      mergeCollectedSlices le more (u.drop a) (v.drop b)

end EN.Certificate.DataOnlyMerge

namespace EN.Certificate.DataOnlyMerge

theorem appendLength {left right : List α} {l r : Nat}
    (hleft : left.length = l) (hright : right.length = r) :
    (left ++ right).length = l + r := by
  rw [List.length_append, hleft, hright]

theorem congrArg₂ (f : α → β → γ) {a b : α} {c d : β} (hab : a = b) (hcd : c = d) : f a c = f b
    d := by
  cases hab
  cases hcd
  rfl

theorem takeDropWindow {α : Type u} (before window after : List α)
    (lead offset count : Nat) (hbefore : before.length = lead)
    (hwindow : offset + count ≤ window.length) :
    ((before ++ (window ++ after)).drop (lead + offset)).take count =
      (window.drop offset).take count := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    show lead + offset - before.length = offset by omega]
  rw [List.drop_append_of_le_length (by omega)]
  exact List.take_append_of_le_length (by rw [List.length_drop]; omega)

/-- A full page in an ordered window input, with its checked length. -/
abbrev FullPage (width : Nat) := { rows : ReplayTerms // rows.length = width }

/-- Reassemble the original page sequence and its last, possibly partial, page. -/
def gather {width : Nat} (pages : List (FullPage width)) (last : ReplayTerms) : ReplayTerms :=
  pages.foldr (fun page remaining => page.val ++ remaining) last

/-- Drop complete pages from the reconstructed rows using their checked lengths. -/
theorem dropFullPages {width : Nat} (pages : List (FullPage width)) (last : ReplayTerms)
    (count : Nat) (bound : count ≤ pages.length) :
    (gather pages last).drop (width * count) = gather (pages.drop count) last := by
  induction count generalizing pages with
  | zero => rw [Nat.mul_zero, List.drop_zero, List.drop_zero]
  | succ count ih =>
    cases pages with
    | nil => simp at bound
    | cons page rest =>
      have bound' : count ≤ rest.length := Nat.le_of_succ_le_succ bound
      have dropped : ((page.val ++ gather rest last).drop width) = gather rest last :=
        List.drop_left' page.property
      rw [Nat.mul_succ, Nat.add_comm (width * count) width, ← List.drop_drop]
      change (((page.val ++ gather rest last).drop width).drop (width * count)) =
        gather (rest.drop count) last
      rw [dropped, ih rest bound']

/-- Take a window contained in the first page without traversing the remaining rows. -/
theorem takeWithinPage (page rest : ReplayTerms) (offset count : Nat)
    (bound : offset + count ≤ page.length) :
    ((page ++ rest).drop offset).take count = (page.drop offset).take count := by
  rw [List.drop_append_of_le_length (Nat.le_trans (Nat.le_add_right _ _) bound)]
  apply List.take_append_of_le_length
  rw [List.length_drop]
  exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact bound)

/-- Drop complete pages and then an offset from the remaining rows. -/
theorem dropFullPagesOffset {width : Nat} (pages : List (FullPage width))
    (last : ReplayTerms) (page offset : Nat) (bound : page ≤ pages.length) :
    (gather pages last).drop (width * page + offset) =
      (gather (pages.drop page) last).drop offset := by
  rw [← List.drop_drop, dropFullPages pages last page bound]

end EN.Certificate.DataOnlyMerge
