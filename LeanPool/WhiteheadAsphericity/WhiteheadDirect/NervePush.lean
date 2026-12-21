/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveMap

/-!
# The map of nerves induced by a colouring

A witness to refinement sends a nonempty intersection to the
intersection of its colours. The coordinate formula itself depends
only on the colours, even when the underlying spaces differ.
-/

@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect.Nerve.Coloring

variable {X Y : Type*} {I B : Type} [Fintype I] [Fintype B]
    {V : I → Set X} {U : B → Set Y} {φ : I → B} (C : Coloring V U φ)

/-- Choose a target point compatible with all cover memberships of the given source point. -/
def witness (x : X) := (C.refines x).choose

/-- Combine the source weights in the nerve of the cover pulled back along the chosen witness. -/
def weights : C(Nerve V,Nerve (fun b => C.witness ⁻¹' U b)) :=
  Nerve.map φ (fun i x hx => (C.refines x).choose_spec i hx)

/-- Read the combined barycentric weights as a point of the target nerve. -/
def push : C(Nerve V,Nerve U) where
  toFun y := ⟨(C.weights y).val,(C.weights y).property.1,(C.weights y).property.2.1,by
    obtain ⟨x,hx⟩ := (C.weights y).property.2.2
    exact ⟨C.witness x,hx⟩⟩
  continuous_toFun := (continuous_subtype_val.comp C.weights.continuous).subtype_mk _

theorem push_mem_iff (y : Nerve V) (b : B) :
    C.push y ∈ star U b ↔ ∃ i, φ i = b ∧ y ∈ star V i :=
  Nerve.map_mem_iff (V := V) (U := fun j => C.witness ⁻¹' U j) φ
    (fun i x hx => (C.refines x).choose_spec i hx) y b

theorem push_val [DecidableEq B] (y : Nerve V) (b : B) :
    (C.push y).val b = ∑ i, if φ i = b then y.val i else 0 := by
  change (C.weights y).val b = _
  erw [weights,Nerve.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : φ i = b <;> simp [h]

end WhiteheadDirect.Nerve.Coloring
