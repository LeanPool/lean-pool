/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.GlobalAlgebra

/-! # Global Count -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
/-- The three-element subsets of `S` satisfying the Fon-Der-Flaass rule. -/
def globalFDF (G : V → V → Prop) (S : Finset V) : Finset (Finset V) :=
  (S.powersetCard 3).filter (globalGood G)

open scoped Classical in
/-- Forget the order and repetitions in an ordered triple of vertices. -/
def globalTripSet (x : V × V × V) : Finset V := {x.1, x.2.1, x.2.2}

open scoped Classical in
/-- The ordered triples from `S` that satisfy the Fon-Der-Flaass rule on distinct vertices. -/
def globalOrd (G : V → V → Prop) (S : Finset V) : Finset (V × V × V) :=
  (S ×ˢ (S ×ˢ S)).filter (fun x => globalGoodOrd G x.1 x.2.1 x.2.2)

open scoped Classical in
private theorem globalTrip_maps (G : V → V → Prop) (S : Finset V) :
    (globalOrd G S : Set (V × V × V)).MapsTo globalTripSet (globalFDF G S) := by
  rintro ⟨x, y, z⟩ hx
  change (x, y, z) ∈ globalOrd G S at hx
  unfold globalOrd at hx
  have hf := Finset.mem_filter.mp hx
  obtain ⟨hmx, hmyz⟩ := Finset.mem_product.mp hf.1
  obtain ⟨hmy, hmz⟩ := Finset.mem_product.mp hmyz
  obtain ⟨hxy, hxz, hyz, hg⟩ := hf.2
  change globalTripSet (x, y, z) ∈ globalFDF G S
  unfold globalFDF
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨?_, card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩⟩, hg⟩
  intro t ht
  change t ∈ ({x, y, z} : Finset V) at ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

open scoped Classical in
private theorem globalTrip_card (G : V → V → Prop) (S e : Finset V)
    (he : e ∈ globalFDF G S) :
    ((globalOrd G S).filter (fun x => globalTripSet x = e)).card = 6 := by
  simp only [globalFDF, mem_filter, mem_powersetCard] at he
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp he.1.2
  have ha : a ∈ S := he.1.1 (by simp)
  have hb : b ∈ S := he.1.1 (by simp)
  have hc : c ∈ S := he.1.1 (by simp)
  let L : Finset (V × V × V) :=
    {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
  have eqL : (globalOrd G S).filter (fun x => globalTripSet x = {a, b, c}) = L := by
    ext p
    rcases p with ⟨x, y, z⟩
    constructor
    · intro hx
      obtain ⟨hx0, hset⟩ := Finset.mem_filter.mp hx
      unfold globalOrd at hx0
      have hord : globalGoodOrd G x y z := (Finset.mem_filter.mp hx0).2
      obtain ⟨hxy, hxz, hyz, _⟩ := hord
      change ({x, y, z} : Finset V) = {a, b, c} at hset
      have hx' : x = a ∨ x = b ∨ x = c := by
        have hx : x ∈ ({a, b, c} : Finset V) := hset ▸ (mem_insert_self x {y, z})
        simpa using hx
      have hy' : y = a ∨ y = b ∨ y = c := by
        have hy : y ∈ ({a, b, c} : Finset V) := hset ▸ (by simp : y ∈ ({x, y, z} : Finset V))
        simpa using hy
      have hz' : z = a ∨ z = b ∨ z = c := by
        have hz : z ∈ ({a, b, c} : Finset V) := hset ▸ (by simp : z ∈ ({x, y, z} : Finset V))
        simpa using hz
      simp only [L, mem_insert, mem_singleton, Prod.mk.injEq]
      clear hx hx0 hset
      rcases hx' with rfl | rfl | rfl <;>
        rcases hy' with rfl | rfl | rfl <;>
        rcases hz' with rfl | rfl | rfl <;>
        first
        | exact False.elim (hxy rfl)
        | exact False.elim (hxz rfl)
        | exact False.elim (hyz rfl)
        | simp
    · have H (x y z : V) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
          (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
          (hset : ({x, y, z} : Finset V) = {a, b, c}) :
          (x, y, z) ∈ (globalOrd G S).filter (fun w => globalTripSet w = {a, b, c}) := by
        refine Finset.mem_filter.mpr ⟨?_, hset⟩
        unfold globalOrd
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hx, Finset.mem_product.mpr ⟨hy, hz⟩⟩, ?_⟩
        exact ⟨hxy, hxz, hyz, hset.symm ▸ he.2⟩
      simp only [L, mem_insert, mem_singleton, Prod.mk.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals
        refine H _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first
          | assumption
          | exact Ne.symm hab
          | exact Ne.symm hac
          | exact Ne.symm hbc
          | ext t; simp [or_comm, or_left_comm]
  rw [eqL]
  simp [L, card_insert_of_notMem, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]

open scoped Classical in
theorem globalCount_eq (G : V → V → Prop) (S : Finset V) :
    globalSum3 S (fun u v w => bit (globalGoodOrd G u v w)) =
      6 * ((globalFDF G S).card : ℤ) := by
  have hc : (globalOrd G S).card = 6 * (globalFDF G S).card := by
    rw [card_eq_sum_card_fiberwise (globalTrip_maps G S)]
    calc
      _ = ∑ _ ∈ globalFDF G S, (6 : ℕ) :=
        sum_congr rfl fun e he => globalTrip_card G S e he
      _ = _ := by simp [Nat.mul_comm]
  have hsum : globalSum3 S (fun u v w => bit (globalGoodOrd G u v w)) =
      ((globalOrd G S).card : ℤ) := by
    simp only [globalSum3, globalOrd, bit, card_eq_sum_ones, Nat.cast_sum,
      sum_filter]
    rw [Finset.sum_product]
    apply sum_congr rfl
    intro x hx
    rw [Finset.sum_product]
    simp
  rw [hsum]
  exact_mod_cast hc

end Fdf
