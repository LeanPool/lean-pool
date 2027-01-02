/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Data.Finset.BooleanAlgebra
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Walk
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Stake
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Switch

/-! # Baskets of shares and their densities -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise

variable {p : Stage}

open scoped Classical in
/-- Finite sets of shares. -/
abbrev Basket (p : Stage) := Finset (Share p)

-- Shortcuts for the composite instances behind complements of baskets.
open scoped Classical in
instance fintypeShare (p : Stage) : Fintype (Share p) := inferInstance

open scoped Classical in
instance decidableEqShare (p : Stage) : DecidableEq (Share p) := inferInstance

namespace Basket

open scoped Classical in
/-- Hub mask for a set of shares. -/
def roof (s : Basket p) : Scope p
  | .inl (_,v) => v ∈ s
  | .inr _ => False

open scoped Classical in
/-- The basket of shares whose first component lies in the mask `M`. -/
def load (M : Mask p) : Basket p := Finset.univ.filter (fun v => M v.1)

open scoped Classical in
/-- The cardinality of the basket divided by twice the number of shares. -/
def density (s : Basket p) : ℝ := s.card / (2 * (Fintype.card (Share p) : ℝ))

open scoped Classical in
theorem density_load (M : Mask p) : density (load M) = stake M := by
  rw [density,stake,shareCount,Fintype.card_subtype]
  congr 2

open scoped Classical in
theorem density_bound (s : Basket p) : 0 ≤ density s ∧ density s ≤ 1 := by
  unfold density
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast (Finset.card_le_univ s).trans (show _ ≤ 2*Fintype.card (Share p) by omega)

open scoped Classical in
theorem density_all (p : Stage) : density (Finset.univ : Basket p) = 1/2 := by
  rw [density,Finset.card_univ]
  field_simp

open scoped Classical in
theorem roof_load (M : Mask p) (x : Slot p) :
    roof (load M) x ↔ x.house = true ∧ M x.node := by
  cases x <;> simp [load,roof,Slot.node,Slot.house]

open scoped Classical in
theorem roof_all (x : Slot p) : roof Finset.univ x ↔ x.house = true := by
  cases x <;> simp [roof,Slot.house]

variable {s t : Basket p}

open scoped Classical in
/-- Additive relation. -/
def Adds (s t u : Basket p) := Disjoint s t ∧ s ∪ t = u

open scoped Classical in
theorem Adds.disj {u} (h : Adds s t u) (x) : roof s x → ¬ roof t x := by
  cases x
  · exact fun a b => Finset.disjoint_left.mp h.1 a b
  · exact False.elim

open scoped Classical in
theorem Adds.cover {u} (h : Adds s t u) (x) : roof u x ↔ roof s x ∨ roof t x := by
  rw [←h.2]; cases x <;> simp [roof]

open scoped Classical in
theorem Adds.sum {u} (h : Adds s t u) : density u = density s + density t := by
  rw [←h.2,density,Finset.card_union_of_disjoint h.1,Nat.cast_add,add_div]
  rfl

open scoped Classical in
theorem adds_compl (s : Basket p) : Adds s sᶜ Finset.univ := ⟨disjoint_compl_right, by simp⟩

open scoped Classical in
/-- Basket operation adding the cardinal of s to t,
wrapping at total cardinality. -/
def Advance (s t u : Basket p) :=
  (∃ v : Basket p, s.card = v.card ∧ Adds t v u) ∨
    ∃ v : Basket p, (tᶜ).card = v.card ∧ Adds u v s

open scoped Classical in
theorem exists_advance (s t : Basket p) : ∃ u, Advance s t u := by
  rcases le_total s.card (tᶜ).card with e | e
  · obtain ⟨v,hv,eq⟩ := Finset.exists_subset_card_eq e
    exact ⟨_,Or.inl ⟨v,eq.symm, disjoint_compl_right.mono_right hv, rfl⟩⟩
  · obtain ⟨v,hv,eq⟩ := Finset.exists_subset_card_eq e
    exact ⟨s \ v,Or.inr ⟨v,eq.symm, Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hv⟩⟩

open scoped Classical in
private def send (e : s ≃ t) : Slot p → Slot p
  | .inl (f,v) => hub f (if h : v ∈ s then e ⟨v,h⟩ else v : Share p)
  | .inr u => .inr u

open scoped Classical in
private theorem maps (e : s ≃ t) {x : Slot p} (h : roof s x) : roof t (send e x) := by
  rcases x with ⟨f,v⟩|_
  · rw [send,dite_eq_left (show v ∈ s from h)]
    exact (e ⟨v,h⟩).property
  · exact h

open scoped Classical in
private theorem back (e : s ≃ t) {x : Slot p} (h : roof s x) :
    send e.symm (send e x) = x := by
  rcases x with ⟨f,v⟩|_
  · rw [send,dite_eq_left (show v ∈ s from h),hub,send,dite_eq_left (e ⟨v,h⟩).property]
    simp [hub]
  · rfl

open scoped Classical in
/-- Exchangeability by color. -/
theorem exchange (h : s.card = t.card) :
    ∃ S : Switch p, S.src = roof s ∧ S.dst = roof t := by
  let e : s ≃ t := Fintype.equivOfCardEq (by simpa)
  exact ⟨{
    toFun := send e
    invFun := send e.symm
    source := {x | roof s x}
    target := {x | roof t x}
    map_source' _ hx := maps e hx
    map_target' _ hx := maps e.symm hx
    left_inv' _ hx := back e hx
    right_inv' _ hx := back e.symm hx
    booth := by rintro (_|_) <;> exact fun _ => rfl
  },rfl,rfl⟩

end Basket
end OAI.NumberTheory.EllipticRank.Geo
