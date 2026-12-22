/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages

/-! Check the canonical target patterns for the selected graph mask. -/

@[expose] public section

namespace EN.Certificate.ReplayTargetKeys.Mask0048565



/-- The stored list of target pattern keys for active graph mask 48565. -/
def keys48565 : List PatternKey := [
  ⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩
]

theorem check : sevenTargetsWithFastImagesOK (48565 : ActiveMask 5)
    EN.Certificate.ReplayFastImages.Mask0048565.images keys48565 = true := by
  decide +kernel

theorem keys48565_valid (key : PatternKey) (h : key ∈ keys48565) : ∃ K, serialize K = key :=
  sevenTargetsWithFastImagesOK_sound (48565 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel))
      EN.Certificate.ReplayFastImages.Mask0048565.images
      EN.Certificate.ReplayFastImages.Mask0048565.images_eq keys48565 check key h

end EN.Certificate.ReplayTargetKeys.Mask0048565
