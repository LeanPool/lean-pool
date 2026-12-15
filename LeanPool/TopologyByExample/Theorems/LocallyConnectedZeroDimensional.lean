/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Connectedness
public import Mathlib.Topology.Separation.GDelta

/-!
# Perfect normality of locally connected zero-dimensional spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology
namespace TopologyByExample
variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [ZeroDimensionalSpace X]

/-- Every open set in a locally connected zero-dimensional space is closed. -/
theorem isClosed_of_isOpen_of_locallyConnected_zeroDimensional {U : Set X} (hU : IsOpen U) :
    IsClosed U := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨connectedComponent x, ?_, isOpen_connectedComponent, mem_connectedComponent⟩
  intro y hy hyU
  have hsub := connectedComponent_subset_of_isOpen hU hyU
  rw [← connectedComponent_eq hy] at hsub
  exact hx (hsub mem_connectedComponent)

/-- Every closed set in a locally connected zero-dimensional space is open. -/
theorem isOpen_of_isClosed_of_locallyConnected_zeroDimensional {F : Set X} (hF : IsClosed F) :
    IsOpen F := by
  simpa only [compl_compl] using
    (isClosed_of_isOpen_of_locallyConnected_zeroDimensional hF.isOpen_compl).isOpen_compl

/-- A locally connected zero-dimensional space is perfectly normal. -/
theorem perfectlyNormalSpace_of_locallyConnected_zeroDimensional : PerfectlyNormalSpace X where
  normal s t hs ht hst :=
    ⟨s, t, isOpen_of_isClosed_of_locallyConnected_zeroDimensional hs,
      isOpen_of_isClosed_of_locallyConnected_zeroDimensional ht, subset_rfl, subset_rfl, hst⟩
  closed_gdelta _ hs := (isOpen_of_isClosed_of_locallyConnected_zeroDimensional hs).isGδ

end TopologyByExample
