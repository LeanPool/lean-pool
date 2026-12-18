/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceGlue
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphIndex
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.UnusedCell

/-!
# A finite stage graph as a parametrized graph space

The open one-cells are disjoint from every vertex, and every parameter
in an open edge is uniquely recovered by the CW chart. Numbering these
charts makes the graph gluing lemma available on old stages too.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

namespace EdgeMap

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

theorem path_meets_point (e : edge X) (t : I) (i : vertex X) (he : path e t = point i) :
    t = 0 ∨ t = 1 := by
  apply (path_notMem_openCell_iff e t).mp
  rw [he]
  intro hx
  have hp : (point i).val ∈ RelCWComplex.openCell 0 i :=
    RelCWComplex.map_zero_mem_openCell 0 i
  have heq := RelCWComplex.eq_of_not_disjoint_openCell
    (Set.not_disjoint_iff.mpr ⟨_, hx, hp⟩)
  exact Nat.one_ne_zero (Sigma.mk.inj heq).1

theorem path_meets_path (e f : edge X) (s t : I) (hs : ¬ (s = 0 ∨ s = 1))
    (he : path e s = path f t) : e = f ∧ s = t := by
  have ht : ¬ (t = 0 ∨ t = 1) := by
    intro ht
    obtain ⟨v, hv⟩ := endpoint f t ht
    exact hs (path_meets_point e s v (he.trans hv))
  have hx : (path e s).val ∈ RelCWComplex.openCell 1 e :=
    Classical.byContradiction fun h => hs ((path_notMem_openCell_iff e s).mp h)
  have hy : (path f t).val ∈ RelCWComplex.openCell 1 f :=
    Classical.byContradiction fun h => ht ((path_notMem_openCell_iff f t).mp h)
  rw [he] at hx
  have eq := RelCWComplex.eq_of_not_disjoint_openCell
    (Set.not_disjoint_iff.mpr ⟨_, hx, hy⟩)
  obtain rfl : e = f := eq_of_heq (Sigma.mk.inj eq).2
  exact ⟨rfl, (path_injective_or_endpoints e s t (congrArg Subtype.val he)).resolve_right
    (fun h => hs h.1)⟩

end EdgeMap

namespace GraphIndex

attribute [local instance] Stage.internal

variable {A : Stage.{u}} {V E : Type} (G : GraphIndex A V E)

/-- Construct the graph realization from a finite CW graph and its chosen indexing. -/
def toSpace (hf : CWComplex.Finite A.carrier) : GraphSpace.{u} V E G.vertex := by
  letI : CWComplex.Finite A.carrier := hf
  letI : CompactSpace A.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  letI : CompactSpace (EdgeMap.graph A.carrier) :=
    isCompact_iff_compactSpace.mp (actualAttachment (X := A.carrier) 2 A.dim).closed_lower.isCompact
  refine {
    space := EdgeMap.graph A.carrier
    point := fun i => EdgeMap.point (X := A.carrier) (G.vert i)
    path := fun e => EdgeMap.path (X := A.carrier) (G.edge e)
    zero := fun e => Subtype.ext (G.starts (e, true))
    one := fun e => Subtype.ext (G.ends (e, true))
    pinj := fun _ _ he => G.point_injective (congrArg Subtype.val he)
    away := fun _ t _ he => EdgeMap.path_meets_point _ t _ he
    disj := fun e f s t hs0 hs1 he =>
      (EdgeMap.path_meets_path _ _ s t (fun h => h.elim hs0 hs1) he).imp_left
        (fun h => G.edge.injective h)
    cover := ?_ }
  intro x
  rcases EdgeMap.cover x with ⟨i, rfl⟩|⟨e, t, rfl⟩
  · obtain ⟨j, rfl⟩ := G.vert.surjective i
    exact .inl ⟨j, rfl⟩
  · obtain ⟨f, rfl⟩ := G.edge.surjective e
    exact .inr ⟨f, t, rfl⟩

end GraphIndex
end WhiteheadDirect
