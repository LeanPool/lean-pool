/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveMap

/-!
# Refinement of a pulled-back cover

A refinement on the domain of a continuous map induces a map between
the two nerves. The two composites to the target nerve are homotopic
by straight segments whenever both coordinate maps are subordinate.
-/

@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect.Nerve

variable {X Y J K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Fintype J] [Fintype K]
    {V : J → Set X} {U : K → Set Y} (f : C(X, Y))
    (φ : J → K) (h : ∀ j, V j ⊆ f ⁻¹' U (φ j))

/-- Send a vector in the nerve of the pulled-back cover to the same vector in the target nerve. -/
def pull (U : K → Set Y) : C(Nerve (fun k => f ⁻¹' U k),Nerve U) where
  toFun y := ⟨y.val,y.property.1,y.property.2.1,by
    obtain ⟨x,hx⟩ := y.property.2.2
    exact ⟨f x,hx⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Push a nerve point along a continuous map and a compatible assignment of cover indices. -/
def along (h : ∀ j, V j ⊆ f ⁻¹' U (φ j)) : C(Nerve V,Nerve U) :=
  (pull f U).comp (map (U := fun k => f ⁻¹' U k) φ h)

theorem along_mem_iff (y : Nerve V) (k : K) :
    along f φ h y ∈ star U k ↔ ∃ j, φ j = k ∧ y ∈ star V j :=
  map_mem_iff (U := fun k => f ⁻¹' U k) φ h y k

theorem along_homotopic (a : C(X, Nerve V)) (b : C(Y, Nerve U))
    (ha : ∀ j, a ⁻¹' star V j ⊆ V j) (hb : ∀ k, b ⁻¹' star U k ⊆ U k) :
    ((along f φ h).comp a).Homotopic (b.comp f) := by
  apply homotopic
  intro x
  refine ⟨f x,?_⟩
  rintro k (hx|hx)
  · obtain ⟨j,rfl,hj⟩ := (along_mem_iff f φ h (a x) k).mp ((mem_star_iff _ _ _).mpr hx)
    exact h j (ha j hj)
  · exact hb k ((mem_star_iff U k (b (f x))).mpr hx)

end WhiteheadDirect.Nerve
