/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

/-! Verify that these serialized key lists agree with the canonical catalogue. -/

@[expose] public section

namespace EN.Certificate.ReplayCatalogueKeys.Size6


/-- The serialized canonical patterns for active graph mask 659. -/
def keys659 : List PatternKey := [
  ⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 659, 0, 0, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 659, 0, 0, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 659, 0, 0, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 659, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 0, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 659, 0, 1, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 659, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 659, 0, 1, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 659, 0, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 659, 0, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 659, 0, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 659, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 659, 0, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 659, 0, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 659, 0, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 659, 0, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 659, 0, 9, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 659, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 659, 0, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 659, 0, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 659, 4, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 659, 4, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 659, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 4, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 659, 4, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 659, 4, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 659, 4, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 659, 4, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 659, 4, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 7, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 659, 7, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 659, 7, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 659, 7, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 659, 7, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 7, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 659, 7, 9, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 659, 7, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 659, 7, 9, #[1, 0, 0, 0, 0, 0]⟩
]

theorem keys659_eq : compactKeysOfMask (659 : ActiveMask 4)
    (compactStabilizer (659 : ActiveMask 4)) = keys659 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys659_valid (k : PatternKey) (hk : k ∈ keys659) : ∃ K, serialize K = k := by
  rw [← keys659_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 662. -/
def keys662 : List PatternKey := []

theorem keys662_eq : compactKeysOfMask (662 : ActiveMask 4)
    (compactStabilizer (662 : ActiveMask 4)) = keys662 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys662_valid (k : PatternKey) (hk : k ∈ keys662) : ∃ K, serialize K = k := by
  rw [← keys662_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 663. -/
def keys663 : List PatternKey := [
  ⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 0, 0, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 0, 0, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 0, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 0, 1, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 0, 1, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 663, 0, 1, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 0, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 0, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 0, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 0, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 0, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 0, 9, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 0, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 0, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 1, 1, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 1, 1, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 1, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 663, 1, 1, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 1, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 1, 2, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 1, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 1, 2, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 2, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 1, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 1, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 1, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 663, 1, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 1, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 1, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 1, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 663, 1, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 1, 9, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 1, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 663, 1, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 4, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 4, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 4, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 4, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 4, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 4, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 4, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 4, 9, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 4, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 4, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 4, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 7, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 7, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 7, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 7, 9, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 7, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 7, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 7, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 663, 9, 9, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 663, 9, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 663, 9, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 663, 9, 9, #[1, 0, 0, 0, 0, 0]⟩
]

theorem keys663_eq : compactKeysOfMask (663 : ActiveMask 4)
    (compactStabilizer (663 : ActiveMask 4)) = keys663 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys663_valid (k : PatternKey) (hk : k ∈ keys663) : ∃ K, serialize K = k := by
  rw [← keys663_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 671. -/
def keys671 : List PatternKey := [
  ⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 0, 0, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 0, 0, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 671, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 0, 1, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 671, 0, 1, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 0, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 0, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 671, 0, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 0, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 0, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 671, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 671, 0, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 0, 9, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 671, 0, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 4, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 671, 4, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 7, 9, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 7, 9, #[1, 0, 0, 0, 0, 0]⟩
]

theorem keys671_eq : compactKeysOfMask (671 : ActiveMask 4)
    (compactStabilizer (671 : ActiveMask 4)) = keys671 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys671_valid (k : PatternKey) (hk : k ∈ keys671) : ∃ K, serialize K = k := by
  rw [← keys671_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 684. -/
def keys684 : List PatternKey := []

theorem keys684_eq : compactKeysOfMask (684 : ActiveMask 4)
    (compactStabilizer (684 : ActiveMask 4)) = keys684 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys684_valid (k : PatternKey) (hk : k ∈ keys684) : ∃ K, serialize K = k := by
  rw [← keys684_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 685. -/
def keys685 : List PatternKey := []

theorem keys685_eq : compactKeysOfMask (685 : ActiveMask 4)
    (compactStabilizer (685 : ActiveMask 4)) = keys685 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys685_valid (k : PatternKey) (hk : k ∈ keys685) : ∃ K, serialize K = k := by
  rw [← keys685_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 687. -/
def keys687 : List PatternKey := []

theorem keys687_eq : compactKeysOfMask (687 : ActiveMask 4)
    (compactStabilizer (687 : ActiveMask 4)) = keys687 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys687_valid (k : PatternKey) (hk : k ∈ keys687) : ∃ K, serialize K = k := by
  rw [← keys687_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 691. -/
def keys691 : List PatternKey := [
  ⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 691, 0, 0, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 691, 0, 0, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 691, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 691, 0, 1, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 691, 0, 1, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 691, 0, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 691, 0, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 691, 0, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 691, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 691, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 0, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 691, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 691, 0, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 691, 0, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 4, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 691, 4, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 691, 4, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 691, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 691, 4, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 691, 4, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 691, 4, 7, #[0, 1, 0, 0, 0, 0]⟩
]

theorem keys691_eq : compactKeysOfMask (691 : ActiveMask 4)
    (compactStabilizer (691 : ActiveMask 4)) = keys691 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys691_valid (k : PatternKey) (hk : k ∈ keys691) : ∃ K, serialize K = k := by
  rw [← keys691_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The active masks in catalogue chunk 6, in enumeration order. -/
def masks6 : List (ActiveMask 4) := [659, 662, 663, 671, 684, 685, 687, 691]

/-- The concatenated canonical lists for the masks in catalogue chunk 6. -/
def part6 : List PatternKey := keys659 ++ keys662 ++ keys663 ++ keys671 ++ keys684 ++ keys685 ++
    keys687 ++ keys691

theorem part6_eq : compactCatalogue masks6 = part6 := by
  simp only [compactCatalogue, masks6, List.flatMap_cons, List.flatMap_nil,
    keys659_eq, keys662_eq, keys663_eq, keys671_eq, keys684_eq, keys685_eq, keys687_eq,
      keys691_eq, part6, List.append_nil, List.append_assoc]

end EN.Certificate.ReplayCatalogueKeys.Size6
