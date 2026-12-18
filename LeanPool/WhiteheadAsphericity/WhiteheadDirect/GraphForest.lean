/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Forest

/-!
# Collapsing disjoint closed edges

Injectivity on the incident ends makes the selected closed edges a
disjoint family of embedded intervals. Their union includes precisely
those open edges and their endpoint vertices, and hence is an actual
CW subcomplex. This also handles the empty family.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

namespace EdgeMap

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

theorem edge_subcomplex [Finite ι] (p : ι → edge X) :
    ∃ D : CWComplex.Subcomplex (univ : Set X),
      (D : Set X) = ⋃ i, range ((incl (graph X)).comp (path (p i))) := by
  let U := ⋃ i, range ((incl (graph X)).comp (path (p i)))
  have hc : IsClosed U := isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((incl (graph X)).comp (path (p i))).continuous).isClosed
  let cells (n : ℕ) := {i : RelCWComplex.cell (univ : Set X) n | RelCWComplex.openCell n i ⊆ U}
  refine ⟨RelCWComplex.Subcomplex.mk U cells hc ?_, rfl⟩
  rw [empty_union]
  apply Subset.antisymm
  · exact iUnion_subset fun _ => iUnion_subset fun i => i.property
  · intro x hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hx
    by_cases h : t = 0 ∨ t = 1
    · obtain ⟨v, hv⟩ := endpoint (p i) t h
      have hp : (point v).val ∈ U := by
        rw [← hv]
        exact mem_iUnion.mpr ⟨i, t, rfl⟩
      have keep : v ∈ cells 0 := by
        rintro _ ⟨z, _, rfl⟩
        rw [Subsingleton.elim z 0]
        exact hp
      refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨⟨v, keep⟩, ?_⟩⟩
      change (path (p i) t).val ∈ RelCWComplex.openCell 0 v
      rw [hv]
      exact RelCWComplex.map_zero_mem_openCell 0 v
    · have keep : p i ∈ cells 1 := by
        refine (RelCWComplex.openCell_subset_closedCell 1 (p i)).trans ?_
        rw [← path_range (p i)]
        exact subset_iUnion (fun j => range ((incl (graph X)).comp (path (p j)))) i
      exact mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨⟨p i, keep⟩, Classical.byContradiction
        fun hn => h ((path_notMem_openCell_iff (p i) t).mp hn)⟩⟩

end EdgeMap

namespace GraphSpace

variable {V E J : Type} {v : E × Bool → V} (G : GraphSpace.{u} V E v)

private theorem end_sign (e : E) (t : I) (h : t = 0 ∨ t = 1) :
    ∃ b : Bool, t = (if b then 0 else 1) ∧ G.path e t = G.point (v (e, b)) := by
  rcases h with rfl|rfl
  · exact ⟨true, rfl, G.zero e⟩
  · exact ⟨false, rfl, G.one e⟩

theorem matching_paths (R : Set E) (matching : Set.InjOn v {a : E × Bool | a.1 ∈ R})
    (e f : R) (s t : I) (he : G.path e.val s = G.path f.val t) : e = f ∧ s = t := by
  by_cases hs : s = 0 ∨ s = 1
  · obtain ⟨b, hb, hp⟩ := G.end_sign e.val s hs
    have ht := G.away _ t _ (he.symm.trans hp)
    obtain ⟨c, hc, hq⟩ := G.end_sign f.val t ht
    have eq : (e.val, b) = (f.val, c) := matching e.property f.property
      (G.pinj (hp.symm.trans (he.trans hq)))
    obtain ⟨ef, rfl⟩ := Prod.mk.inj eq
    exact ⟨Subtype.ext ef, hb.trans hc.symm⟩
  · exact (G.disj _ _ s t (fun h => hs (.inl h)) (fun h => hs (.inr h)) he).imp_left
      fun h => Subtype.ext h

namespace Attached

attribute [local instance] Stage.internal

variable {G : GraphSpace.{u} V E v} {r : J → C(Period.S, G.space)} (A : G.Attached r)
    {Y : Type*} [TopologicalSpace Y]

theorem forest (q : C(A.stage.carrier, Y)) (R : Set E) [Finite R]
    (matching : Set.InjOn v {a : E × Bool | a.1 ∈ R})
    (onto : Function.Surjective q)
    (fibres : ∀ x y, q x = q y ↔ x = y ∨ ∃ e : R,
      (∃ t, (A.base (G.path e.val t)).val = x) ∧ (∃ t, (A.base (G.path e.val t)).val = y)) :
    ForestCollapse q := by
  let d (e : R) : C(I, A.stage.carrier) :=
    ⟨fun t => (A.base (G.path e.val t)).val,
      continuous_subtype_val.comp (A.base.continuous.comp (G.path e.val).continuous)⟩
  have eq (e f : R) (s t : I) (he : d e s = d f t) : e = f ∧ s = t :=
    G.matching_paths R matching e f s t (A.base.injective (Subtype.ext he))
  obtain ⟨D, hD⟩ := EdgeMap.edge_subcomplex (X := A.stage.carrier) (fun e : R => A.edges e.val)
  refine ForestCollapse.mk D (fun e => range (d e)) q
    ⟨onto, fibres, fun e => (isCompact_range (d e).continuous).isClosed, ?_, ?_, ?_⟩
  · intro e f hef
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨t, he⟩
    exact hef (eq e f s t he.symm).1
  · rw [hD]
    exact iUnion_congr fun e => congrArg Set.range (funext (A.path e.val))
  · intro e
    have hi : Function.Injective (d e) := fun s t he => (eq e e s t he).2
    let h : I ≃ₜ range (d e) := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective (d e) hi) ((d e).continuous.subtype_mk _)
    let : ContractibleSpace I :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
    exact h.symm.contractibleSpace

end Attached
end GraphSpace
end WhiteheadDirect
