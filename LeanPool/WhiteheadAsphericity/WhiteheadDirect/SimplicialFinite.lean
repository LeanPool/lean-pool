/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialSpace
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveFactor

/-!
# Finite vertex sets and the geometric nerve

The coordinate map identifies the weak realization with the nerve of
the vertex incidence sets. Even if faces are listed infinitely often,
their distinct vertex sets give a finite closed cover of the nerve.
-/

@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect.Simplices

variable {J T : Type*} (D : Simplices J T)

/-- The face indices incident to a given vertex. -/
def sets (i : J) : Set T := {t | i ∈ D.face t}

theorem sets_ne (i : J) : (D.sets i).Nonempty := D.cover i

variable [Fintype J]

theorem supported (y : Nerve D.sets) (t : T)
    (hz : ∀ i, i ∉ D.face t → y.val i = 0) : y.val ∈ D.simplex t := by
  refine ⟨y.property.1, ?_, hz⟩
  exact (Finset.sum_subset (Finset.subset_univ (D.face t)) (fun i _ => hz i)).trans
    y.property.2.1

/-- Regard the barycentric coordinates of a realized point as a point of the incidence nerve. -/
def toNerve (x : D.Space) : Nerve D.sets := by
  refine ⟨x.val, ?_⟩
  obtain ⟨t,hx,hs,hz⟩ := x.property
  refine ⟨hx, ?_, t, fun i h => by_contra fun hn => h (hz i hn)⟩
  exact (Finset.sum_subset (Finset.subset_univ (D.face t)) (fun i _ => hz i)).symm.trans hs

/-- Regard a point of the incidence nerve as a point of the finite simplicial realization. -/
def ofNerve (y : Nerve D.sets) : D.Space := by
  refine ⟨y.val, ?_⟩
  obtain ⟨t,ht⟩ := y.property.2.2
  exact ⟨t,D.supported y t (fun i hi => by_contra fun hn => hi (ht _ hn))⟩

theorem continuous_ofNerve : Continuous D.ofNerve := by
  let piece (a : Set.range D.face) := {y : Nerve D.sets | ∀ i, i ∉ a.val → y.val i = 0}
  have closed (a : Set.range D.face) : IsClosed (piece a) := by
    unfold piece
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have cov : (⋃ a, piece a) = univ := by
    apply Set.iUnion_eq_univ_iff.mpr
    intro y
    obtain ⟨t,ht⟩ := y.property.2.2
    exact ⟨⟨D.face t,t,rfl⟩,fun i hi => by_contra fun hn => hi (ht _ hn)⟩
  rw [← continuousOn_univ, ← cov]
  refine (locallyFinite_of_finite piece).continuousOn_iUnion closed ?_
  rintro ⟨_,t,rfl⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  let r (y : piece ⟨D.face t,t,rfl⟩) : D.simplex t :=
    ⟨y.val.val,D.supported y.val t y.property⟩
  have h : Continuous r := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact (D.continuous_chart t).comp h

/-- Identify the finite realization with the nerve of the vertex-incidence cover. -/
def nerve : D.Space ≃ₜ Nerve D.sets where
  toFun := D.toNerve
  invFun := D.ofNerve
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := D.continuous_val.subtype_mk _
  continuous_invFun := D.continuous_ofNerve

@[simp] theorem nerve_val (x : D.Space) : (D.nerve x).val = x.val := rfl

@[simp] theorem nerve_symm_val (y : Nerve D.sets) : (D.nerve.symm y).val = y.val := rfl

@[simp] theorem nerve_mem_star (x : D.Space) (i : J) :
    D.nerve x ∈ Nerve.star D.sets i ↔ x ∈ D.star i := Iff.rfl

theorem two {K : Type} [Fintype K] (S : Simplices K T) : Nerve.Two S.sets := by
  intro y
  obtain ⟨t,h⟩ := y.property.2.2
  have sub : {i | 0 < y.val i} ⊆ (S.face t : Set K) := fun i hi => h i (ne_of_gt hi)
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_coe_finset _).le.trans (S.small t))

end WhiteheadDirect.Simplices
