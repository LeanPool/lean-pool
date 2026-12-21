/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayDataCore
public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge

/-! Transfer checks from the certificate data to the staged coefficient and support laws. -/

@[expose] public section

namespace EN.Certificate.DataOnlyMergeBridge

open EN.Certificate

theorem comparator_eq : EN.Certificate.replayPatternDescending =
    EN.Certificate.DataOnlyMerge.replayPatternDescending := rfl

theorem merge_eq (le : PatternKey → PatternKey → Bool) (fuel : Nat) (left right :
    EN.Certificate.DataOnlyMerge.ReplayTerms) :
    EN.Certificate.mergeCollected le fuel left right =
      EN.Certificate.DataOnlyMerge.mergeCollected le fuel left right := rfl

theorem mergeSlices_eq (le : PatternKey → PatternKey → Bool) (schedule : List (Nat × Nat))
    (left right : EN.Certificate.DataOnlyMerge.ReplayTerms) :
    EN.Certificate.mergeCollectedSlices le schedule left right =
      EN.Certificate.DataOnlyMerge.mergeCollectedSlices le schedule left right := rfl

theorem stagedMerge_eq_data (schedule : List (Nat × Nat)) (left right :
    EN.Certificate.DataOnlyMerge.ReplayTerms) :
    EN.Certificate.mergeCollectedSlices EN.Certificate.replayPatternDescending schedule left right =
      EN.Certificate.DataOnlyMerge.mergeCollectedSlices
        EN.Certificate.DataOnlyMerge.replayPatternDescending schedule left right := rfl

theorem congrArg₂ (f : α → β → γ) {a b : α} {c d : β} (hab : a = b) (hcd : c = d) : f a c = f b
    d :=
  EN.Certificate.DataOnlyMerge.congrArg₂ f hab hcd

theorem transfer (schedule : List (Nat × Nat))
    {left right dataLeft dataRight expected : EN.Certificate.DataOnlyMerge.ReplayTerms}
    (hl : left = dataLeft) (hr : right = dataRight)
    (checked : EN.Certificate.DataOnlyMerge.mergeCollectedSlices
      EN.Certificate.DataOnlyMerge.replayPatternDescending schedule dataLeft dataRight =
      expected) :
    EN.Certificate.mergeCollectedSlices EN.Certificate.replayPatternDescending schedule left
      right = expected :=
  (congrArg₂ (EN.Certificate.mergeCollectedSlices EN.Certificate.replayPatternDescending
    schedule) hl hr).trans checked

end EN.Certificate.DataOnlyMergeBridge
