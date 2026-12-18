/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TopologyImports

/-!
# Finite refinement by path components

Use pairs consisting of an original index and a component as the new
indices. This removes duplicate copies of a component before the finite
subcover is chosen. The original cover itself need not be finite.
-/

@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect

variable {X J : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]

/-- The frontier of an open set's path component lies outside the set. -/
theorem frontier_pathComponentIn_outside {U : Set X} (op : IsOpen U) (x : X) :
    frontier (pathComponentIn U x) ⊆ Uᶜ := by
  rw [(op.pathComponentIn x).frontier_eq]
  rintro y ⟨hy,hout⟩ hin
  obtain ⟨z,hz,hx⟩ := mem_closure_iff.mp hy _ (op.pathComponentIn y)
    (mem_pathComponentIn_self hin)
  have he := (pathComponentIn_congr hz).symm.trans (pathComponentIn_congr hx)
  exact hout (he ▸ mem_pathComponentIn_self hin)

variable [CompactSpace X]

theorem refine_components_full (U : J → Set X) (op : ∀ j, IsOpen (U j))
    (cov : ∀ x, ∃ j, x ∈ U j) :
    ∃ (n : ℕ) (V : Fin n → Set X) (φ : Fin n → J),
      (∀ i, IsOpen (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧
      (∀ i, IsPathConnected (V i)) ∧ (∀ i, V i ⊆ U (φ i)) ∧
      (∀ i j x, x ∈ V i → x ∈ V j → φ i = φ j → i = j) ∧
      ∀ i, ∃ x ∈ U (φ i), V i = pathComponentIn (U (φ i)) x := by
  classical
  let A := {a : J × Set X // ∃ x ∈ U a.1, a.2 = pathComponentIn (U a.1) x}
  let C (a : A) := a.val.2
  have opened (a : A) : IsOpen (C a) := by
    obtain ⟨x,_,hx⟩ := a.property
    unfold C
    rw [hx]
    exact (op a.val.1).pathComponentIn x
  have covers : (univ : Set X) ⊆ ⋃ a, C a := by
    intro x _
    obtain ⟨j,hj⟩ := cov x
    exact mem_iUnion.mpr ⟨⟨(j,pathComponentIn (U j) x),x,hj,rfl⟩,mem_pathComponentIn_self hj⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover C opened covers
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let V (i : Fin s.card) := C (e i).val
  let φ (i : Fin s.card) := (e i).val.val.1
  have comp (i) : ∃ x ∈ U (φ i), V i = pathComponentIn (U (φ i)) x := (e i).val.property
  refine ⟨s.card,V,φ,fun i => opened _,?_,?_,?_,?_,comp⟩
  · intro x
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨ha',hx⟩ := mem_iUnion.mp ha
    obtain ⟨i,hi⟩ := e.surjective ⟨a,ha'⟩
    exact ⟨i,by unfold V; rw [hi]; exact hx⟩
  · intro i
    obtain ⟨x,hx,he⟩ := comp i
    rw [he]
    exact isPathConnected_pathComponentIn hx
  · intro i
    obtain ⟨x,_,he⟩ := comp i
    rw [he]
    exact pathComponentIn_subset
  · intro i j x hi hj he
    have atPoint (k) (hk : x ∈ V k) : V k = pathComponentIn (U (φ k)) x := by
      obtain ⟨y,_,hy⟩ := comp k
      rw [hy] at hk ⊢
      exact (pathComponentIn_congr hk).symm
    apply e.injective
    refine Subtype.ext (Subtype.ext (Prod.ext he ?_))
    change V i = V j
    rw [atPoint i hi,atPoint j hj,he]

theorem refine_components (U : J → Set X) (op : ∀ j, IsOpen (U j))
    (cov : ∀ x, ∃ j, x ∈ U j) :
    ∃ (n : ℕ) (V : Fin n → Set X) (φ : Fin n → J),
      (∀ i, IsOpen (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧
      (∀ i, IsPathConnected (V i)) ∧ (∀ i, V i ⊆ U (φ i)) ∧
      (∀ i j x, x ∈ V i → x ∈ V j → φ i = φ j → i = j) := by
  obtain ⟨n,V,φ,vo,vc,vp,vs,vu,_⟩ := refine_components_full U op cov
  exact ⟨n,V,φ,vo,vc,vp,vs,vu⟩

end WhiteheadDirect
