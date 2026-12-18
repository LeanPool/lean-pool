/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.EdgeWeakGraph
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.LinearGraph
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ThirdGraph

/-!
# Relative triangulation of an arbitrary CW one-skeleton

Subdividing all one-cells in thirds gives a simple graph, even in the
presence of loops and parallel edges. A subset containing each closed
edge whose interior it meets becomes a full subcomplex.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

theorem graphTriangulation (R : Set (EdgeMap.graph X))
    (stable : ∀ (i : EdgeMap.edge X) (s : I), s ≠ 0 → s ≠ 1 →
      EdgeMap.path i s ∈ R → ∀ t, EdgeMap.path i t ∈ R) : Nonempty (GraphTriangulation R) := by
  let G := EdgeMap.weakGraph X
  obtain ⟨f, h⟩ := WeakGraph.realize _ _ (WeakGraph.distinct _ _) (WeakGraph.unique _ _)
    (WeakGraph.irreversible _ _) G.subdivide R (G.subdivide_stable R stable)
  exact ⟨{
    K := EdgeMap.vertex X ⊕ EdgeMap.edge X × Bool
    L := (EdgeMap.vertex X ⊕ EdgeMap.edge X × Bool) ⊕ EdgeMap.edge X × Fin 3
    D := WeakGraph.complex (WeakGraph.fromV (EdgeMap.left (X := X)))
      (WeakGraph.toV (EdgeMap.right (X := X)))
    small := WeakGraph.small _ _
    e := f
    keep := G.subdivide.pt ⁻¹' R
    mem := h }⟩

end WhiteheadDirect
