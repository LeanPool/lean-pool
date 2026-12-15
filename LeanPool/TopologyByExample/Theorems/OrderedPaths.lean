/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.OrderedCovering
public import LeanPool.TopologyByExample.Theorems.GridProperties

/-!
# Paths in orders with no separable interval

An open set contained in the closure of a countable ambient set is separable
in its own topology. A nonconstant connected separable image in a linear
order contains a nonempty separable interval. Thus a line whose nonempty
open intervals are nonseparable has only constant paths.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- Ambient separability of an open set gives separability in its subspace topology. -/
theorem separableSpace_of_isOpen_isSeparable {X : Type*} [TopologicalSpace X]
    {S : Set X} (ho : IsOpen S) (hs : IsSeparable S) : SeparableSpace S := by
  obtain ⟨C, hCc, hSC⟩ := hs
  refine ⟨Subtype.val ⁻¹' C, hCc.preimage Subtype.val_injective, ?_⟩
  apply Subtype.dense_iff.mpr
  intro x hx
  apply mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨y, hyUS, hyC⟩ := mem_closure_iff.mp (hSC hx) (U ∩ S)
    (hU.inter ho) ⟨hxU, hx⟩
  exact ⟨y, hyUS.1, ⟨⟨y, hyUS.2⟩, hyC, rfl⟩⟩

/-- A connected separable domain has only constant continuous maps into such an order. -/
theorem continuous_apply_eq_of_no_separable_interval {X Y : Type*}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [TopologicalSpace Y] [PreconnectedSpace Y] [SeparableSpace Y]
    (hns : ∀ a b : X, a < b → ¬SeparableSpace (Ioo a b))
    {f : Y → X} (hf : Continuous f) (u v : Y) : f u = f v := by
  have hnot (s t : Y) : ¬f s < f t := by
    intro hst
    have hi : Ioo (f s) (f t) ⊆ range f :=
      Ioo_subset_Icc_self.trans ((isPreconnected_range hf).Icc_subset
        (mem_range_self s) (mem_range_self t))
    exact hns _ _ hst (separableSpace_of_isOpen_isSeparable isOpen_Ioo
      ((isSeparable_range hf).mono hi))
  exact le_antisymm (le_of_not_gt (hnot v u)) (le_of_not_gt (hnot u v))

/-- A line with no nonempty separable interval is totally path disconnected. -/
theorem totallyPathDisconnectedSpace_of_no_separable_interval {X : Type*}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    (hns : ∀ a b : X, a < b → ¬SeparableSpace (Ioo a b)) :
    TotallyPathDisconnectedSpace X where
  eq_of_joined x y h := by
    obtain ⟨p⟩ := h
    simpa using continuous_apply_eq_of_no_separable_interval hns p.continuous 0 1

end TopologyByExample
