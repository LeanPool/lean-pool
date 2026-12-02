/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.TypeStar

/-!
# Extended graph distance under isomorphisms and component inclusion

Mapping a walk by a graph homomorphism preserves its length. Consequently a
homomorphism does not increase extended graph distance, and an isomorphism
preserves it. An ambient walk between vertices of one connected component
remains in that component; inducing the walk preserves its length and gives
equality between the component and ambient extended distances.

The statements allow arbitrary vertex types. In particular, no finite-graph
or decidable-equality assumption is imposed, and infinite distance is retained.

Moved from TNLean, `TNLean/Algebra/GraphDistanceTransport.lean` at commit `49b78ed821` (Apache-2.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The graph induced on a connected component has the ambient extended distance. -/
theorem ConnectedComponent.edist_eq (C : G.ConnectedComponent) (u v : C) :
    C.toSimpleGraph.edist u v = G.edist u.val v.val := by
  classical
  apply le_antisymm ?_ (C.toSimpleGraph_hom.edist_le u v)
  rw [edist_eq_sInf (G := G)]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  have hSupp : ∀ x ∈ p.support, x ∈ C.supp := fun x hx ↦
    (C.mem_supp_iff x).mpr
      ((ConnectedComponent.sound (p.takeUntil x hx).reachable).symm.trans u.property)
  have hlen : (p.induce C.supp hSupp).length = p.length := by
    exact (Walk.length_map (Embedding.induce C.supp).toHom
      (p.induce C.supp hSupp)).symm.trans
        (congrArg (fun w : G.Walk u.val v.val ↦ w.length) (p.map_induce hSupp))
  exact (p.induce C.supp hSupp).edist_le.trans_eq
    (congrArg (fun n : ℕ ↦ (n : ℕ∞)) hlen)

end SimpleGraph
