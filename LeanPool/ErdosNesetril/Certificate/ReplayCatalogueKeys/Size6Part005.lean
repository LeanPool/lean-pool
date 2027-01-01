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


/-- The serialized canonical patterns for active graph mask 623. -/
def keys623 : List PatternKey := []

theorem keys623_eq : compactKeysOfMask (623 : ActiveMask 4)
    (compactStabilizer (623 : ActiveMask 4)) = keys623 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys623_valid (k : PatternKey) (hk : k ∈ keys623) : ∃ K, serialize K = k := by
  rw [← keys623_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 632. -/
def keys632 : List PatternKey := []

theorem keys632_eq : compactKeysOfMask (632 : ActiveMask 4)
    (compactStabilizer (632 : ActiveMask 4)) = keys632 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys632_valid (k : PatternKey) (hk : k ∈ keys632) : ∃ K, serialize K = k := by
  rw [← keys632_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 633. -/
def keys633 : List PatternKey := [
  ⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 0, 0, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 0, 0, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 0, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 633, 0, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 0, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 0, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 0, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 0, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 633, 0, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 0, 5, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 0, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 0, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 3, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 633, 3, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 3, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 3, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 3, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 3, 5, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 633, 3, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 633, 3, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 5, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 3, 9, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 633, 3, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 3, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 3, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 5, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 5, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 633, 5, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 5, 5, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 5, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 5, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 5, 6, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 5, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 5, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 633, 5, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 5, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 633, 9, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 633, 9, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 633, 9, 9, #[1, 0, 0, 0, 0, 0]⟩
]

theorem keys633_eq : compactKeysOfMask (633 : ActiveMask 4)
    (compactStabilizer (633 : ActiveMask 4)) = keys633 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys633_valid (k : PatternKey) (hk : k ∈ keys633) : ∃ K, serialize K = k := by
  rw [← keys633_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 635. -/
def keys635 : List PatternKey := [
  ⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 0, 0, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 0, 0, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 0, 1, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 0, 1, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 0, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 635, 0, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 0, 3, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 0, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 0, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 5, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 0, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 0, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 6, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 0, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 0, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 635, 0, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 635, 3, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 3, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 3, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 3, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 3, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 3, 5, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 635, 3, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 3, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 3, 5, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 3, 6, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 3, 6, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 635, 3, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 3, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 3, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 635, 3, 6, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 5, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 5, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 5, 5, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 5, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 5, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 5, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 635, 5, 6, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 6, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 6, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 6, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 635, 6, 6, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 635, 6, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 635, 6, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 635, 6, 9, #[1, 0, 0, 0, 0, 0]⟩
]

theorem keys635_eq : compactKeysOfMask (635 : ActiveMask 4)
    (compactStabilizer (635 : ActiveMask 4)) = keys635 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys635_valid (k : PatternKey) (hk : k ∈ keys635) : ∃ K, serialize K = k := by
  rw [← keys635_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 639. -/
def keys639 : List PatternKey := [
  ⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 0, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 639, 0, 0, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 0, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 639, 0, 1, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 639, 0, 1, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 639, 0, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 639, 0, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 639, 0, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 5, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 639, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 0, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 639, 3, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 3, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 639, 3, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 3, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 639, 3, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 639, 5, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 5, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 639, 5, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 5, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 639, 5, 6, #[1, 0, 0, 0, 0, 0]⟩
]

theorem keys639_eq : compactKeysOfMask (639 : ActiveMask 4)
    (compactStabilizer (639 : ActiveMask 4)) = keys639 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys639_valid (k : PatternKey) (hk : k ∈ keys639) : ∃ K, serialize K = k := by
  rw [← keys639_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 655. -/
def keys655 : List PatternKey := []

theorem keys655_eq : compactKeysOfMask (655 : ActiveMask 4)
    (compactStabilizer (655 : ActiveMask 4)) = keys655 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys655_valid (k : PatternKey) (hk : k ∈ keys655) : ∃ K, serialize K = k := by
  rw [← keys655_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 656. -/
def keys656 : List PatternKey := []

theorem keys656_eq : compactKeysOfMask (656 : ActiveMask 4)
    (compactStabilizer (656 : ActiveMask 4)) = keys656 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys656_valid (k : PatternKey) (hk : k ∈ keys656) : ∃ K, serialize K = k := by
  rw [← keys656_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 657. -/
def keys657 : List PatternKey := []

theorem keys657_eq : compactKeysOfMask (657 : ActiveMask 4)
    (compactStabilizer (657 : ActiveMask 4)) = keys657 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys657_valid (k : PatternKey) (hk : k ∈ keys657) : ∃ K, serialize K = k := by
  rw [← keys657_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The active masks in catalogue chunk 5, in enumeration order. -/
def masks5 : List (ActiveMask 4) := [623, 632, 633, 635, 639, 655, 656, 657]

/-- The concatenated canonical lists for the masks in catalogue chunk 5. -/
def part5 : List PatternKey := keys623 ++ keys632 ++ keys633 ++ keys635 ++ keys639 ++ keys655 ++
    keys656 ++ keys657

theorem part5_eq : compactCatalogue masks5 = part5 := by
  simp only [compactCatalogue, masks5, List.flatMap_cons, List.flatMap_nil,
    keys623_eq, keys632_eq, keys633_eq, keys635_eq, keys639_eq, keys655_eq, keys656_eq,
      keys657_eq, part5, List.append_nil, List.append_assoc]

end EN.Certificate.ReplayCatalogueKeys.Size6
