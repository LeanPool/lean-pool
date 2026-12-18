/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MeshSign
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.FlatCover
public import LeanPool.WhiteheadAsphericity.CyclicTowers.Presentation

/-!
# Killing the paths out of one vertex

Reachability is propagated across an overlapping pair, in either
orientation. The union of the reachable charts is clopen. Recording
the effect of each path on every vertex potential lets us specialize
to the presented group only after the paths have been chosen.
-/

@[expose] public section

open Set Topology CyclicTowers.Presentation
namespace WhiteheadDirect.Mesh

universe u

variable {X : Type*} {J : Type u} [TopologicalSpace X] (U : J → Set X)
    (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (conn : ∀ i, IsConnected (U i)) (v : J)

include op cov conn in
theorem propagate [PreconnectedSpace X] (R : J → Prop) (start : R v)
    (step : ∀ i j x, x ∈ U i → x ∈ U j → R i → R j) (j : J) : R j := by
  let S := {x | ∃ i, x ∈ U i ∧ R i}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨i,hi,hr⟩
    exact Filter.mem_of_superset ((op i).mem_nhds hi) fun y hy => ⟨i,hy,hr⟩
  have hc : IsClosed S := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    obtain ⟨i,hi⟩ := cov x
    refine Filter.mem_of_superset ((op i).mem_nhds hi) ?_
    rintro y hy ⟨k,hk,hr⟩
    exact hx ⟨i,hi,step k i y hk hy hr⟩
  obtain ⟨x,hx⟩ := (conn v).nonempty
  have whole : S = univ := (show IsClopen S from ⟨hc,ho⟩).eq_univ ⟨x,v,hx,start⟩
  obtain ⟨y,hy⟩ := (conn j).nonempty
  obtain ⟨k,hk,hr⟩ := show y ∈ S by rw [whole]; exact mem_univ _
  exact step k j y hk hy hr

variable [LinearOrder J]

private def Reaches (i : J) : Prop :=
  ∃ w : FreeGroup (E U),
    (incidence (a U) (b U) w).toAdd = Finsupp.single i 1 - Finsupp.single v 1 ∧
    ∀ (G : Type u) [Group G] (m : FreeGroup (E U) →* G) (q : J → G),
      (∀ e, q (b U e) = m (FreeGroup.of e) * q (a U e)) → q i = m w * q v

omit [TopologicalSpace X] in
private theorem reach_next (i j : J) (x : X) (hi : x ∈ U i) (hj : x ∈ U j)
    (r : Reaches U v i) : Reaches U v j := by
  rcases lt_trichotomy i j with h|rfl|h
  · obtain ⟨w,hw,eval⟩ := r
    let e : E U := ⟨(i,j),h,x,hi,hj⟩
    refine ⟨FreeGroup.of e * w,?_,?_⟩
    · rw [map_mul,toAdd_mul,hw]
      simp [incidence,a,b,e]
    · intro G _ m q eq
      rw [map_mul,mul_assoc,← eval G m q eq]
      exact eq e
  · exact r
  · obtain ⟨w,hw,eval⟩ := r
    let e : E U := ⟨(j,i),h,x,hj,hi⟩
    refine ⟨(FreeGroup.of e)⁻¹ * w,?_,?_⟩
    · rw [map_mul,toAdd_mul,hw]
      simp [incidence,a,b,e]
    · intro G _ m q eq
      have he : q i = m (FreeGroup.of e) * q j := eq e
      rw [map_mul,map_inv,mul_assoc,← eval G m q eq,he,inv_mul_cancel_left]

include op cov conn in
theorem paths [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    ∃ path : {i : J // i ≠ v} → FreeGroup (E U),
      (∀ i, (incidence (a U) (b U) (path i)).toAdd =
        Finsupp.single i.val 1 - Finsupp.single v 1) ∧
      Subsingleton (Old (Sum.elim (rel U) path)) := by
  have base : Reaches U v v := ⟨1,by simp,by intros; simp⟩
  have all := propagate U op cov conn v (Reaches U v) base (reach_next U v)
  choose path inc eval using fun i : {i : J // i ≠ v} => all i.val
  refine ⟨path,inc,?_⟩
  let r := Sum.elim (rel U) path
  let m := PresentedGroup.mk (range r)
  have killed (i) : m (r i) = 1 := PresentedGroup.one_of_mem (mem_range_self i)
  let f (e : E U) := m (FreeGroup.of e)
  have law (t : F U) : f (bc U t) * f (ab U t) = f (ac U t) := by
    have h : m (rel U t) = 1 := killed (.inl t)
    rw [rel,triangle,map_mul,map_mul,map_inv,inv_mul_eq_one] at h
    exact h.symm
  obtain ⟨g,agree,cocycle⟩ := orient U f law
  obtain ⟨q,hq⟩ := flatGlobal U op cov g cocycle conn
  have eq (e : E U) : q (b U e) = m (FreeGroup.of e) * q (a U e) := by
    obtain ⟨x,hi,hj⟩ := e.property.2
    exact (hq (a U e) (b U e) x hi hj).trans (by rw [agree])
  have chartValue (i : J) : q i = q v := by
    by_cases h : i = v
    · rw [h]
    let j : {i : J // i ≠ v} := ⟨i,h⟩
    have k : m (path j) = 1 := killed (.inr j)
    exact (eval j _ m q eq).trans (by rw [k,one_mul])
  have trivial : m = 1 := by
    refine FreeGroup.ext_hom _ _ fun e => ?_
    have he := eq e
    rw [chartValue,chartValue (a U e)] at he
    exact mul_right_cancel (he.symm.trans (one_mul _).symm)
  constructor
  intro u w
  obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective _ u
  obtain ⟨y,rfl⟩ := PresentedGroup.mk_surjective _ w
  change m x = m y
  rw [trivial]
  rfl

end WhiteheadDirect.Mesh
