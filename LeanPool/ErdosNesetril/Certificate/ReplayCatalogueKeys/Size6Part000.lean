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


/-- The serialized canonical patterns for active graph mask 0. -/
def keys0 : List PatternKey := []

theorem keys0_eq : compactKeysOfMask (0 : ActiveMask 4)
    (compactStabilizer (0 : ActiveMask 4)) = keys0 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys0_valid (k : PatternKey) (hk : k ∈ keys0) : ∃ K, serialize K = k := by
  rw [← keys0_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 1. -/
def keys1 : List PatternKey := []

theorem keys1_eq : compactKeysOfMask (1 : ActiveMask 4)
    (compactStabilizer (1 : ActiveMask 4)) = keys1 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys1_valid (k : PatternKey) (hk : k ∈ keys1) : ∃ K, serialize K = k := by
  rw [← keys1_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 3. -/
def keys3 : List PatternKey := []

theorem keys3_eq : compactKeysOfMask (3 : ActiveMask 4)
    (compactStabilizer (3 : ActiveMask 4)) = keys3 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys3_valid (k : PatternKey) (hk : k ∈ keys3) : ∃ K, serialize K = k := by
  rw [← keys3_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 7. -/
def keys7 : List PatternKey := []

theorem keys7_eq : compactKeysOfMask (7 : ActiveMask 4)
    (compactStabilizer (7 : ActiveMask 4)) = keys7 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys7_valid (k : PatternKey) (hk : k ∈ keys7) : ∃ K, serialize K = k := by
  rw [← keys7_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 15. -/
def keys15 : List PatternKey := []

theorem keys15_eq : compactKeysOfMask (15 : ActiveMask 4)
    (compactStabilizer (15 : ActiveMask 4)) = keys15 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys15_valid (k : PatternKey) (hk : k ∈ keys15) : ∃ K, serialize K = k := by
  rw [← keys15_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 31. -/
def keys31 : List PatternKey := [
  ⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 31, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 31, 0, 0, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 31, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 31, 0, 1, #[1, 0, 0, 0, 0, 0]⟩
]

theorem keys31_eq : compactKeysOfMask (31 : ActiveMask 4)
    (compactStabilizer (31 : ActiveMask 4)) = keys31 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys31_valid (k : PatternKey) (hk : k ∈ keys31) : ∃ K, serialize K = k := by
  rw [← keys31_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 35. -/
def keys35 : List PatternKey := []

theorem keys35_eq : compactKeysOfMask (35 : ActiveMask 4)
    (compactStabilizer (35 : ActiveMask 4)) = keys35 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys35_valid (k : PatternKey) (hk : k ∈ keys35) : ∃ K, serialize K = k := by
  rw [← keys35_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The serialized canonical patterns for active graph mask 36. -/
def keys36 : List PatternKey := []

theorem keys36_eq : compactKeysOfMask (36 : ActiveMask 4)
    (compactStabilizer (36 : ActiveMask 4)) = keys36 := by
  rw [compactKeysOfMask_grouped]
  decide +kernel

theorem keys36_valid (k : PatternKey) (hk : k ∈ keys36) : ∃ K, serialize K = k := by
  rw [← keys36_eq, compactKeysOfMask_eq _
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ rfl] at hk
  obtain ⟨K, _, he⟩ := List.mem_map.mp hk
  exact ⟨K, he⟩

/-- The active masks in catalogue chunk 0, in enumeration order. -/
def masks0 : List (ActiveMask 4) := [0, 1, 3, 7, 15, 31, 35, 36]

/-- The concatenated canonical lists for the masks in catalogue chunk 0. -/
def part0 : List PatternKey := keys0 ++ keys1 ++ keys3 ++ keys7 ++ keys15 ++ keys31 ++ keys35 ++
    keys36

theorem part0_eq : compactCatalogue masks0 = part0 := by
  simp only [compactCatalogue, masks0, List.flatMap_cons, List.flatMap_nil,
    keys0_eq, keys1_eq, keys3_eq, keys7_eq, keys15_eq, keys31_eq, keys35_eq, keys36_eq, part0,
      List.append_nil, List.append_assoc]

end EN.Certificate.ReplayCatalogueKeys.Size6
