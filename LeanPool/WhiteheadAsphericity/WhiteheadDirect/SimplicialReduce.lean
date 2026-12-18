/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialFinite
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialMap
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialCompact

/-!
# Factoring compact maps through a finite simplicial subcomplex

Retain the vertices in the support of the image. Generating faces in
the restricted complex are precisely the subsets of these vertices
contained in an old simplex. Forget empty intersections.
-/
@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect.Simplices
universe u

variable {K L J T : Type*} (D : Simplices K L) (M : Simplices J T)

/-- The nonempty finite subsets of the selected vertices whose images lie in one ambient face. -/
abbrev Parts {K : Type} (f : K → J) :=
  {s : Finset K // s.Nonempty ∧ ∃ t, ∀ i ∈ s, f i ∈ M.face t}

open scoped Classical in
/-- The simplicial complex induced on an injectively indexed subset of vertices. -/
def part {K : Type} (f : K → J) (inj : Function.Injective f) : Simplices K (M.Parts f) where
  face := Subtype.val
  cover i := by
    obtain ⟨t,hi⟩ := M.cover (f i)
    exact ⟨⟨{i},Finset.singleton_nonempty _,t,fun j hj => by
      rwa [Finset.mem_singleton.mp hj]⟩,Finset.mem_singleton_self _⟩
  small s := by
    obtain ⟨t,ht⟩ := s.property.2
    have le : s.val.image f ⊆ M.face t := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      exact ht _ hk
    simpa only [Finset.card_image_of_injective _ inj] using
      (Finset.card_le_card le).trans (M.small t)

/-- The canonical inclusion of the induced complex into the ambient complex. -/
def partInclusion {K : Type} (f : K → J) (inj : Function.Injective f) :
    (M.part f inj).Inclusion M := ⟨f,inj,fun s => s.property.2⟩

private theorem restrict_coords {K : Type} [Fintype K] (f : K → J) (inj : Function.Injective f)
    (y : M.Space) (sub : ∀ i, y ∈ M.star i → i ∈ range f) :
    (fun k => y.val (f k)) ∈ Nerve (M.part f inj).sets := by
  classical
  obtain ⟨t,nonneg,sum,off⟩ := y.property
  let s := Finset.univ.filter (fun k => f k ∈ M.face t)
  have miss (i : J) (hi : i ∉ range f) : y.val i = 0 :=
    le_antisymm (not_lt.mp fun hp => hi (sub _ hp)) (nonneg i)
  have inc : s.image f ⊆ M.face t := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hk).2
  have eq : ∑ k, y.val (f k) = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun k hk hn =>
      off (f k) (fun h => hn (Finset.mem_filter.mpr ⟨hk,h⟩)))]
    rw [← Finset.sum_image inj.injOn (f := y.val)]
    exact (Finset.sum_subset inc (fun i hi hn => miss i (by
      rintro ⟨k,rfl⟩
      exact hn (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ
        _,hi⟩,rfl⟩)))).trans sum
  have mem (k : K) (hk : y.val (f k) ≠ 0) : k ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by_contra fun h => hk (off _ h)⟩
  obtain ⟨i,hi⟩ := M.covered y
  obtain ⟨k,rfl⟩ := sub i hi
  exact ⟨fun _ => nonneg _,eq,⟨s,⟨k,mem k (ne_of_gt hi)⟩,t,
    fun _ h => (Finset.mem_filter.mp h).2⟩,mem⟩

theorem finite_map {X : Type*} [TopologicalSpace X] [CompactSpace X] (g : C(X, M.Space)) :
    ∃ (K L : Type) (_ : Fintype K) (_ : Finite L) (S : Simplices K L)
      (e : S.Inclusion M) (p : C(X,Nerve S.sets)), ∀ x, e.map (S.nerve.symm (p x)) = g x := by
  let R := {i : J | ∃ y ∈ range g, y ∈ M.star i}
  have fin : R.Finite := M.finite_support _ (isCompact_range g.continuous)
  let : Finite R := fin
  let e := (Finite.equivFin R).symm
  let f := Subtype.val ∘ e
  have inj := Subtype.val_injective.comp e.injective
  have sub (x : X) (i : J) (hi : g x ∈ M.star i) : i ∈ range f := by
    let j : R := ⟨i,g x,mem_range_self x,hi⟩
    exact ⟨e.symm j,congrArg Subtype.val (e.apply_symm_apply j)⟩
  let S := M.part f inj
  let p : C(X,Nerve S.sets) := ⟨fun x => ⟨_,M.restrict_coords f inj (g x) (sub x)⟩,
    (continuous_pi fun k => (continuous_apply (f k)).comp
      (M.continuous_val.comp g.continuous)).subtype_mk _⟩
  let d := M.partInclusion f inj
  refine ⟨_,M.Parts f,_,inferInstance,S,d,p,?_⟩
  intro x
  apply Space.ext
  funext i
  rw [d.map_val]
  by_cases h : i ∈ range d.vertex
  · obtain ⟨k,rfl⟩ := h
    rw [d.on_vertex]
    rfl
  · rw [d.outside _ _ h]
    obtain ⟨_,nn,_⟩ := (g x).property
    exact le_antisymm (nn i) (not_lt.mp fun hp => h (sub x i hp))

end WhiteheadDirect.Simplices
