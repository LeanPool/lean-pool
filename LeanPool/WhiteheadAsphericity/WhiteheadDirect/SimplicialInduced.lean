/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialMap

/-!
# Closed embeddings of full simplicial subcomplexes

The preimage of a generating simplex under a full inclusion is contained
in a single simplex. This reduces the closed map test to compact subsets
of individual simplices, including for complexes with infinitely many faces.
-/

@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect.Simplices
universe u

variable {K L J T : Type*} {D : Simplices K L} {M : Simplices J T}

private theorem simplex_compact (D : Simplices K L) (l : L) : IsCompact (D.simplex l) := by
  refine (isCompact_Icc (a := (0 : K → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · unfold simplex
    rw [Set.ofPred_and,Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
    · rw [Set.ofPred_forall]
      refine isClosed_iInter fun i => ?_
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
  · intro x hx
    refine ⟨hx.1,fun i => ?_⟩
    change x i ≤ 1
    by_cases hi : i ∈ D.face l
    · exact (Finset.single_le_sum (fun j _ => hx.1 j) hi).trans hx.2.1.le
    · rw [hx.2.2 i hi]
      exact zero_le_one

namespace Inclusion

variable (e : D.Inclusion M)
    (full : ∀ t, {i | e.vertex i ∈ M.face t}.Nonempty →
      ∃ l, ∀ i, e.vertex i ∈ M.face t → i ∈ D.face l)

private theorem injective_map : Function.Injective e.map := by
  intro x y he
  refine Space.ext (funext fun i => ?_)
  have h := congrFun (congrArg Space.val he) (e.vertex i)
  simpa only [e.map_val,e.on_vertex] using h

private theorem contained (x : D.Space) (t : T) (hx : (e.map x).val ∈ M.simplex t)
    (l : L) (hl : ∀ i, e.vertex i ∈ M.face t → i ∈ D.face l) : x.val ∈ D.simplex l := by
  obtain ⟨s,h⟩ := x.property
  have off (i : K) (hi : i ∉ D.face l) : x.val i = 0 := by
    rw [← e.on_vertex x.val i]
    exact hx.2.2 _ (fun he => hi (hl i he))
  refine ⟨h.1, ?_, off⟩
  exact (Finset.sum_congr_of_eq_on_inter (fun i _ => h.2.2 i)
    (fun i _ => off i) (fun _ _ _ => rfl)).trans h.2.1

include full in
theorem image (y : M.Space) :
    y ∈ range e.map ↔ ∀ i, y ∈ M.star i → i ∈ range e.vertex := by
  classical
  constructor
  · rintro ⟨x,rfl⟩ i hi
    exact by_contra fun hn => ne_of_gt hi (e.outside _ _ hn)
  intro h
  obtain ⟨t,ht⟩ := y.property
  obtain ⟨j,hj⟩ := M.covered y
  obtain ⟨k,rfl⟩ := h _ hj
  obtain ⟨l,hl⟩ := full t ⟨k,by_contra fun hn => ne_of_gt hj (ht.2.2 _ hn)⟩
  have off (i : J) (hi : i ∉ (D.face l).image e.vertex) : y.val i = 0 := by
    apply le_antisymm _ (ht.1 i)
    by_contra! hpos
    obtain ⟨r,rfl⟩ := h _ hpos
    exact hi (Finset.mem_image.mpr ⟨r,hl r (by_contra fun hn => hpos.ne' (ht.2.2 _ hn)),rfl⟩)
  have mem : y.val ∘ e.vertex ∈ D.simplex l := by
    refine ⟨fun i => ht.1 _,?_,fun i hi => ht.2.2 _ (fun he => hi (hl i he))⟩
    change (∑ i ∈ D.face l, y.val (e.vertex i)) = 1
    rw [← Finset.sum_image e.inj.injOn]
    exact (Finset.sum_congr_of_eq_on_inter (fun i _ => ht.2.2 i)
      (fun i _ => off i) (fun _ _ _ => rfl)).trans ht.2.1
  refine ⟨⟨_,l,mem⟩,Space.ext (funext fun i => ?_)⟩
  rw [e.map_val]
  by_cases hi : i ∈ range e.vertex
  · obtain ⟨r,rfl⟩ := hi
    exact e.on_vertex _ r
  · rw [e.outside _ i hi]
    exact (le_antisymm (not_lt.mp fun hpos => hi (h _ hpos)) (ht.1 i)).symm

include full in
theorem closedEmbedding : IsClosedEmbedding e.map := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap e.map.continuous e.injective_map ?_
  intro A hA
  apply M.quotient.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  intro t
  change IsClosed (M.chart t ⁻¹' (e.map '' A))
  rcases (M.chart t ⁻¹' (e.map '' A)).eq_empty_or_nonempty with h|⟨z,x,_,hx⟩
  · rw [h]
    exact isClosed_empty
  obtain ⟨k,hk⟩ := D.covered x
  have hk' : e.vertex k ∈ M.face t := by
    by_contra hn
    have e0 := z.property.2.2 _ hn
    have hh := congrFun (congrArg Space.val hx) (e.vertex k)
    rw [e.map_val,e.on_vertex] at hh
    exact ne_of_gt hk (hh.trans e0)
  obtain ⟨l,hl⟩ := full t ⟨k,hk'⟩
  let : CompactSpace (D.simplex l) := isCompact_iff_compactSpace.mp (simplex_compact D l)
  have ha := (hA.preimage (D.continuous_chart l)).isCompact
  let f (z : D.simplex l) := (e.map (D.chart l z)).val
  have hc : Continuous f := M.continuous_val.comp (e.map.continuous.comp (D.continuous_chart l))
  convert (ha.image hc).isClosed.preimage
    (continuous_subtype_val : Continuous (Subtype.val : M.simplex t → J → ℝ)) using 1
  ext w
  constructor
  · rintro ⟨u,hu,he⟩
    have hs : (e.map u).val ∈ M.simplex t := by rw [he]; exact w.property
    exact ⟨⟨u.val,e.contained u t hs l hl⟩,hu,congrArg Space.val he⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨D.chart l u,hu,Space.ext he⟩

end Inclusion

theorem induced {B : Type u} (N : Simplices B T) (S : Set B) :
    ∃ (K L : Type u) (D : Simplices K L) (e : D.Inclusion N),
      IsClosedEmbedding e.map ∧ ∀ y, y ∈ range e.map ↔ ∀ i, y ∈ N.star i → i ∈ S := by
  classical
  let D : Simplices S (range N.face) :=
    { face := fun l => l.val.subtype (· ∈ S)
      cover := by
        intro i
        obtain ⟨t,hi⟩ := N.cover i.val
        exact ⟨⟨N.face t,t,rfl⟩,Finset.mem_subtype.mpr hi⟩
      small := by
        rintro ⟨_,t,rfl⟩
        rw [Finset.card_subtype]
        exact (Finset.card_filter_le _ _).trans (N.small t) }
  let e : D.Inclusion N :=
    { vertex := Subtype.val
      inj := Subtype.val_injective
      faces := by
        rintro ⟨_,t,rfl⟩
        exact ⟨t,fun _ hi => Finset.mem_subtype.mp hi⟩ }
  have full : ∀ t, {i | e.vertex i ∈ N.face t}.Nonempty →
      ∃ l, ∀ i, e.vertex i ∈ N.face t → i ∈ D.face l :=
    fun t _ => ⟨⟨N.face t,t,rfl⟩,fun _ hi => Finset.mem_subtype.mpr hi⟩
  refine ⟨_,_,D,e,e.closedEmbedding full,fun y => ?_⟩
  rw [e.image full,show range e.vertex = S from Subtype.range_val]

end WhiteheadDirect.Simplices
