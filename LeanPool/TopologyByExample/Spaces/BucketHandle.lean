/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.IndecomposableInverseLimits
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
/-!
# The bucket-handle continuum

The carrier is the inverse limit of unit intervals under the tent map.
Its indecomposability follows from the two-subcontinuum bonding criterion.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set
open TopologyByExample.SequentialInverseLimit

namespace TopologyByExample.BucketHandle

/-- One half lies in the unit interval. -/
theorem one_half_mem_unitInterval : (1 / 2 : ℝ) ∈ unitInterval := by constructor <;> norm_num

/-- The midpoint of the unit interval. -/
def midpoint : unitInterval := ⟨1 / 2, one_half_mem_unitInterval⟩

/-- The full tent map on the unit interval. -/
def tent : C(unitInterval, unitInterval) where
  toFun x := ⟨min (2 * (x : ℝ)) (2 - 2 * (x : ℝ)), by
    constructor
    · apply le_min <;> have := x.property.1 <;> have := x.property.2 <;> linarith
    · rcases le_total (x : ℝ) (1 / 2) with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)⟩
  continuous_toFun := by fun_prop

/-- The tent map rises linearly on the left half. -/
theorem tent_of_le_half (x : unitInterval) (hx : (x : ℝ) ≤ 1 / 2) :
    (tent x : ℝ) = 2 * (x : ℝ) := by
  change min (2 * (x : ℝ)) (2 - 2 * (x : ℝ)) = 2 * (x : ℝ)
  exact min_eq_left (by linarith)

/-- The tent map falls linearly on the right half. -/
theorem tent_of_half_le (x : unitInterval) (hx : 1 / 2 ≤ (x : ℝ)) :
    (tent x : ℝ) = 2 - 2 * (x : ℝ) := by
  change min (2 * (x : ℝ)) (2 - 2 * (x : ℝ)) = 2 - 2 * (x : ℝ)
  exact min_eq_right (by linarith)

/-- A connected subset containing zero and the midpoint covers the tent's range. -/
theorem tent_image_eq_univ_of_left {A : Set unitInterval} (hA : IsPreconnected A)
    (h₀ : 0 ∈ A) (hm : midpoint ∈ A) : tent '' A = univ := by
  apply eq_univ_of_forall
  intro y
  let x : unitInterval := ⟨(y : ℝ) / 2, by
    have := y.property.1; have := y.property.2; constructor <;> linarith⟩
  have hxm : x ≤ midpoint := by
    change (y : ℝ) / 2 ≤ 1 / 2
    have := y.property.2
    linarith
  refine ⟨x, hA.Icc_subset h₀ hm ⟨bot_le, hxm⟩, ?_⟩
  apply Subtype.ext
  rw [tent_of_le_half x hxm]
  dsimp [x]
  ring

/-- A connected subset containing the midpoint and one covers the tent's range. -/
theorem tent_image_eq_univ_of_right {A : Set unitInterval} (hA : IsPreconnected A)
    (hm : midpoint ∈ A) (h₁ : 1 ∈ A) : tent '' A = univ := by
  apply eq_univ_of_forall
  intro y
  let x : unitInterval := ⟨1 - (y : ℝ) / 2, by
    have := y.property.1; have := y.property.2; constructor <;> linarith⟩
  have hmx : midpoint ≤ x := by
    change 1 / 2 ≤ 1 - (y : ℝ) / 2
    have := y.property.2
    linarith
  refine ⟨x, hA.Icc_subset hm h₁ ⟨hmx, le_top⟩, ?_⟩
  apply Subtype.ext
  rw [tent_of_half_le x hmx]
  dsimp [x]
  ring

/-- The tent map is onto. -/
theorem surjective_tent : Function.Surjective tent := by
  have h := tent_image_eq_univ_of_left isPreconnected_univ (mem_univ 0) (mem_univ midpoint)
  simpa only [image_univ, Set.range_eq_univ] using h

/-- In a two-connected-set cover, one member has full image under the tent map. -/
theorem tent_cover {A B : Set unitInterval} (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hcover : A ∪ B = univ) : tent '' A = univ ∨ tent '' B = univ := by
  have h₀ : (0 : unitInterval) ∈ A ∪ B := hcover ▸ mem_univ 0
  have hm : midpoint ∈ A ∪ B := hcover ▸ mem_univ midpoint
  have h₁ : (1 : unitInterval) ∈ A ∪ B := hcover ▸ mem_univ 1
  rcases h₀ with h₀ | h₀ <;> rcases hm with hm | hm <;> rcases h₁ with h₁ | h₁
  · exact Or.inl (tent_image_eq_univ_of_left hA h₀ hm)
  · exact Or.inl (tent_image_eq_univ_of_left hA h₀ hm)
  · exact Or.inl (tent_image_eq_univ_of_left hA h₀ (hA.Icc_subset h₀ h₁ ⟨bot_le, le_top⟩))
  · exact Or.inr (tent_image_eq_univ_of_right hB hm h₁)
  · exact Or.inl (tent_image_eq_univ_of_right hA hm h₁)
  · exact Or.inr (tent_image_eq_univ_of_left hB h₀ (hB.Icc_subset h₀ h₁ ⟨bot_le, le_top⟩))
  · exact Or.inr (tent_image_eq_univ_of_left hB h₀ hm)
  · exact Or.inr (tent_image_eq_univ_of_left hB h₀ hm)

/-- The bucket-handle is the actual tent-map inverse limit. -/
abbrev Space := Limit (X := fun _ ↦ unitInterval) (fun _ : ℕ ↦ tent)

/-- Every coordinate projection of the bucket-handle is onto. -/
theorem surjective_projection (n : ℕ) :
    Function.Surjective
      (SequentialInverseLimit.projection (X := fun _ ↦ unitInterval) (fun _ ↦ tent) n) :=
  SequentialInverseLimit.surjective_projection (X := fun _ ↦ unitInterval) _
    (fun _ ↦ surjective_tent) n

instance : Nontrivial Space := by
  obtain ⟨x, hx⟩ := surjective_projection 0 0
  obtain ⟨y, hy⟩ := surjective_projection 0 1
  refine ⟨⟨x, y, ?_⟩⟩
  intro h
  have he := hx.symm.trans ((congrArg
    (SequentialInverseLimit.projection (X := fun _ ↦ unitInterval) (fun _ ↦ tent) 0) h).trans hy)
  exact zero_ne_one he

/-- The tent-map inverse limit is indecomposable. -/
theorem indecomposable : IndecomposableSpace Space :=
  SequentialInverseLimit.indecomposableSpace (X := fun _ ↦ unitInterval) (fun _ ↦ tent)
    (fun _ ↦ surjective_tent)
    (fun _ _ _ _ hA _ hB hcover ↦ tent_cover hA hB hcover)

end TopologyByExample.BucketHandle
