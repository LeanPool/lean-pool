/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Connected.Clopen

/-! Component maximality for the finite arc decomposition in source §2.1 Lemma geom(3). -/

@[expose] public section

namespace Hilbert16
open Set
/-- A connected, relatively clopen subset containing a point is its component in the ambient set.
Source: the omitted component-maximality step in §2.1 Lemma geom(3), written by the agent.
Proof: preconnectedness gives inclusion in the component. In the ambient-set subtype, the
clopen set contains the component of the same point. Taking subtype images gives the reverse
inclusion. No openness of the subset in the original topological space is assumed. -/
theorem componentIn_eq_of_isConnected_isClopen {X : Type*} [TopologicalSpace X]
    {D E : Set X} (hED : E ⊆ D) (hE : IsConnected E)
    (hcl : IsClopen {p : D | p.val ∈ E}) {p : X} (hp : p ∈ E) :
    connectedComponentIn D p = E := by
  apply Subset.antisymm
  · rw [connectedComponentIn_eq_image (hED hp)]
    rintro _ ⟨q, hq, rfl⟩
    exact hcl.connectedComponent_subset hp hq
  · exact hE.isPreconnected.subset_connectedComponentIn hp hED
end Hilbert16
