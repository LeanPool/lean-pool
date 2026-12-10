/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.IndiscreteFactorArcs
public import LeanPool.TopologyByExample.Theorems.DowkerCompactProduct
import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance

/-!
# Additional product transfer theorems

This file exposes two high-yield product transfers:

* `locallyArcConnectedSpace_preconnected_prod_indiscrete` (and its symmetric form):
  the product of a nontrivial connected locally arc-connected space with an indiscrete
  space is locally arc connected.
* `normalSpace_prod_of_compact_regular_secondCountable_left`: symmetric form of
  Dowker's compact-metric product normality theorem.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every nonempty open subset of a nontrivial connected T₁ space has at least two points. -/
theorem nontrivial_open_of_t1_preconnected [T1Space X] [PreconnectedSpace X] [Nontrivial X]
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : U.Nontrivial := by
  by_contra h
  obtain ⟨x, hx⟩ := hne
  have hs : U.Subsingleton := fun a ha b hb ↦ by
    by_contra hab
    exact h ⟨a, ha, b, hb, hab⟩
  have heq : U = {x} := Subset.antisymm (fun y hy ↦ hs hy hx) (singleton_subset_iff.mpr hx)
  have hcl : IsClosed U := heq ▸ isClosed_singleton
  have hall : U = univ := IsClopen.eq_univ ⟨hcl, hU⟩ ⟨x, hx⟩
  obtain ⟨y, hy⟩ := exists_ne x
  have : y ∈ ({x} : Set X) := heq ▸ (hall ▸ mem_univ y)
  exact hy this

/-- A nontrivial connected T₁ locally arc-connected space remains locally arc connected
when multiplied by an indiscrete space. -/
theorem locallyArcConnectedSpace_t1_preconnected_prod_indiscrete
    [T1Space X] [PreconnectedSpace X] [LocallyArcConnectedSpace X] [Nontrivial X]
    [IndiscreteTopology Y] : LocallyArcConnectedSpace (X × Y) :=
  locallyArcConnectedSpace_prod_indiscrete fun _ hU hne ↦
    nontrivial_open_of_t1_preconnected hU hne

/-- An indiscrete space times a nontrivial connected T₁ locally arc-connected space is
locally arc connected. -/
theorem locallyArcConnectedSpace_indiscrete_prod_t1_preconnected
    [IndiscreteTopology X] [T1Space Y] [PreconnectedSpace Y] [LocallyArcConnectedSpace Y]
    [Nontrivial Y] : LocallyArcConnectedSpace (X × Y) :=
  (Homeomorph.locallyArcConnectedSpace_iff (Homeomorph.prodComm X Y)).mpr
    locallyArcConnectedSpace_t1_preconnected_prod_indiscrete

/-- Symmetric form of Dowker's compact-metric product normality theorem. -/
theorem normalSpace_prod_of_compact_regular_secondCountable_left
    [CompactSpace X] [RegularSpace X] [SecondCountableTopology X]
    [NormalSpace Y] [CountablyParacompactSpace Y] : NormalSpace (X × Y) :=
  (Homeomorph.normalSpace_iff (Homeomorph.prodComm X Y)).mpr
    normalSpace_prod_of_countablyParacompactSpace

end TopologyByExample
