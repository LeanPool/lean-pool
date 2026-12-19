/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayDataCore
public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge

/-! Identify the rational row operations with the operations on the certificate data. -/

@[expose] public section

namespace EN.Certificate.DataOnlyMergeBridge

open EN.Certificate

theorem comparator_eq : EN.Certificate.replayPatternDescending =
    EN.Certificate.DataOnlyMerge.replayPatternDescending := rfl

theorem merge_eq (le : PatternKey → PatternKey → Bool) (fuel : Nat) (left right :
    EN.Certificate.DataOnlyMerge.ReplayTerms) :
    EN.Certificate.mergeCollected le fuel left right =
      EN.Certificate.DataOnlyMerge.mergeCollected le fuel left right := by
  induction fuel generalizing left right with
  | zero => rfl
  | succ fuel ih =>
    cases left with
    | nil => rfl
    | cons a left =>
      cases right with
      | nil => rfl
      | cons b right => simp only [EN.Certificate.mergeCollected,
        EN.Certificate.DataOnlyMerge.mergeCollected, ih]

theorem mergeSlices_eq (le : PatternKey → PatternKey → Bool) (schedule : List (Nat × Nat))
    (left right : EN.Certificate.DataOnlyMerge.ReplayTerms) :
    EN.Certificate.mergeCollectedSlices le schedule left right =
      EN.Certificate.DataOnlyMerge.mergeCollectedSlices le schedule left right := by
  induction schedule generalizing left right with
  | nil => rfl
  | cons step schedule ih =>
    cases step with
    | mk a b => simp only [EN.Certificate.mergeCollectedSlices,
      EN.Certificate.DataOnlyMerge.mergeCollectedSlices, merge_eq, ih]

theorem stagedMerge_eq_data (schedule : List (Nat × Nat)) (left right :
    EN.Certificate.DataOnlyMerge.ReplayTerms) :
    EN.Certificate.mergeCollectedSlices EN.Certificate.replayPatternDescending schedule left right =
      EN.Certificate.DataOnlyMerge.mergeCollectedSlices
        EN.Certificate.DataOnlyMerge.replayPatternDescending schedule left right := by
  calc
    _ = EN.Certificate.mergeCollectedSlices EN.Certificate.DataOnlyMerge.replayPatternDescending
      schedule left right :=
      congrArg (fun le => EN.Certificate.mergeCollectedSlices le schedule left right) comparator_eq
    _ = _ := mergeSlices_eq _ _ _ _

theorem congrArg₂ (f : α → β → γ) {a b : α} {c d : β} (hab : a = b) (hcd : c = d) : f a c = f b
    d := by
  cases hab
  cases hcd
  rfl

theorem transfer (schedule : List (Nat × Nat))
    {left right dataLeft dataRight expected : EN.Certificate.DataOnlyMerge.ReplayTerms}
    (hl : left = dataLeft) (hr : right = dataRight)
    (checked : EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending schedule dataLeft dataRight =
      expected) :
    EN.Certificate.mergeCollectedSlices EN.Certificate.replayPatternDescending schedule left
      right = expected :=
  (congrArg₂ (EN.Certificate.mergeCollectedSlices EN.Certificate.replayPatternDescending
    schedule) hl hr).trans
    ((stagedMerge_eq_data schedule dataLeft dataRight).trans checked)

end EN.Certificate.DataOnlyMergeBridge
