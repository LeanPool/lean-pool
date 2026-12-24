/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialSpace

/-!
# Compact subsets of the weak simplicial realization

Choose one point of the compact set for every vertex in its support.
Every subset of the chosen points pulls back to a finite set on each
simplex, hence is closed for the final topology. The chosen points
therefore form a compact discrete set. A point may have been chosen
several times, but it accounts for only finitely many vertices.
-/

@[expose] public section

open Set Topology
namespace WhiteheadDirect.Simplices

variable {J T : Type*} (D : Simplices J T)

theorem finite_support (K : Set D.Space) (h : IsCompact K) :
    {i : J | ∃ y ∈ K, y ∈ D.star i}.Finite := by
  let A := {i : J | ∃ y ∈ K, y ∈ D.star i}
  choose x hx hit using fun i : A => i.property
  have closed (S : Set D.Space) (hs : S ⊆ range x) : IsClosed S := by
    rw [← isOpen_compl_iff]
    change IsOpen (D.q ⁻¹' Sᶜ)
    rw [preimage_compl,isOpen_compl_iff,isClosed_sigma_iff]
    intro t
    change IsClosed (D.chart t ⁻¹' S)
    have inj : Function.Injective (D.chart t) :=
      fun y z hy => Subtype.ext (congrArg Space.val hy)
    have finite : ((Subtype.val : A → J) ⁻¹' ↑(D.face t)).Finite :=
      (D.face t).finite_toSet.preimage Subtype.val_injective.injOn
    apply Set.Finite.isClosed
    refine ((finite.image x).preimage inj.injOn).subset ?_
    intro z hz
    obtain ⟨i,hi⟩ := hs hz
    refine ⟨i,?_,hi⟩
    have pos := hit i
    rw [hi] at pos
    exact by_contra fun hn => ne_of_gt pos (z.property.2.2 i.val hn)
  have disc : IsDiscrete (range x) := by
    refine ⟨discreteTopology_iff_forall_isClosed.mpr ?_⟩
    intro S
    have sub : Subtype.val '' S ⊆ range x := by
      rintro _ ⟨z,_,rfl⟩
      exact z.property
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
      (closed _ sub).preimage (continuous_subtype_val : Continuous (Subtype.val : range x →
        D.Space))
  have points := (h.of_isClosed_subset (closed _ Subset.rfl) (range_subset_iff.mpr hx)).finite disc
  have each (z : D.Space) (_ : z ∈ range x) : {i | z ∈ D.star i}.Finite := by
    obtain ⟨t,ht⟩ := D.support z
    exact (D.face t).finite_toSet.subset fun i hi => ht i hi
  refine (points.biUnion each).subset ?_
  intro i hi
  let a : A := ⟨i,hi⟩
  exact mem_iUnion₂.mpr ⟨x a,mem_range_self a,hit a⟩

end WhiteheadDirect.Simplices
