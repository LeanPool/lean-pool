/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages

/-! Check the canonical target patterns for the selected graph mask. -/

@[expose] public section

namespace EN.Certificate.ReplayTargetKeys.Mask0048694



/-- The stored list of target pattern keys for active graph mask 48694. -/
def keys48694 : List PatternKey := [
  ⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩
]

theorem check : sevenTargetsWithFastImagesOK (48694 : ActiveMask 5)
    EN.Certificate.ReplayFastImages.Mask0048694.images keys48694 = true := by
  decide +kernel

theorem keys48694_valid (key : PatternKey) (h : key ∈ keys48694) : ∃ K, serialize K = key :=
  sevenTargetsWithFastImagesOK_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel))
      EN.Certificate.ReplayFastImages.Mask0048694.images
      EN.Certificate.ReplayFastImages.Mask0048694.images_eq keys48694 check key h

end EN.Certificate.ReplayTargetKeys.Mask0048694
