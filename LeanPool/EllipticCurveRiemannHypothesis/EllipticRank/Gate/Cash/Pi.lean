/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Cash.Part

/-! # Product parts and subparts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

namespace Receipt
open scoped BigOperators

variable {J : Type} [Fintype J]

section
variable {g : Grid}

open scoped Classical in
/-- The inclusion of the labels of `a j` into the labels of the product shape. -/
abbrev plant (a : J → Shape g) (j : J) :
    (a j).Label →+ (Shape.pi a).Label :=
  along (AddMonoidHom.single (fun j => (a j).Sig) j)

open scoped Classical in
lemma plant_same (a : J → Shape g) (j : J) (x) (r) :
    plant a j x r j = x r := by
  change (Pi.single j (x r) : ∀ k, (a k).Sig) j = _
  rw [Pi.single_eq_same]

open scoped Classical in
lemma plant_off (a : J → Shape g) (j : J) (x) (r) {k} (h : k ≠ j) :
    plant a j x r k = 0 := Pi.single_eq_of_ne h _

open scoped Classical in
/-- The projection of labels of the product shape to those of `a j`. -/
abbrev pick (a : J → Shape g) (j : J) :
    (Shape.pi a).Label →+ (a j).Label :=
  along (Pi.evalAddMonoidHom _ j)

end

open scoped Classical in
/-- Combined problem: independent noises, joint test at common
roll, allow coupled input. -/
abbrev pi (q : J → Receipt t r R) : Receipt t r R where
  src := Shape.pi fun j => (q j).src
  dst i := Shape.pi fun j => (q j).dst i
  beam i := {
    toFun x j := (q j).beam i (x j)
    map_zero' := funext (fun j => map_zero ((q j).beam i))
    map_add' x y := funext (fun j => map_add ((q j).beam i) (x j) (y j)) }
  mist i := ∑ j, ((q j).mist i).map (plant (fun k => (q k).dst i) j)

variable (q : J → Receipt t r R)

open scoped Classical in
lemma pi_vol : (pi q).src.vol = ∑ j, (q j).src.vol := by
  rw [← finsum_eq_sum_of_fintype]
  exact Shape.vol_pi _

open scoped Classical in
lemma pi_mist (i) :
    (pi q).mist i = ∑ j, ((q j).mist i).map (plant (fun k => (q k).dst i) j) := rfl

open scoped Classical in
lemma pi_lift (u : Shard.Lift r s) :
    (pi q).lift u = pi (fun j => (q j).lift u) := by
  unfold pi lift
  dsimp
  congr 1
  funext i
  rw [u.copy_fsum]
  exact Finset.sum_congr rfl (fun j _ => u.copy_along ((q j).dst i) _ _ _)

open scoped Classical in
/-- The part of `pi q` onto `q j` given by projection to the `j`-th coordinate. -/
abbrev spot (j : J) : Part (pi q) (q j) where
  src := pick _ j
  dst _ := pick _ j
  wire z := ⟨⟨j,z⟩,rfl,fun _ _ => rfl⟩
  square _ := rfl

open scoped Classical in
lemma spot_noise (j : J) (i) :
    (q j).mist i = ((pi q).mist i).map ((spot q j).dst i) := by
  let a k := (q k).dst i
  symm
  rw [pi_mist,Deck.sum_map,Fintype.sum_eq_single j]
  · rw [Deck.map_map]
    have e : (pick a j).comp (plant a j) = .id _ :=
      AddMonoidHom.ext fun x => funext fun r => plant_same a j x r
    rw [e,Deck.map_id]
  · intro k h
    rw [Deck.map_map]
    have e : (pick a j).comp (plant a k) = 0 :=
      AddMonoidHom.ext fun x => funext fun r => plant_off a k x r h.symm
    rw [e,Deck.map_bot]

open scoped Classical in
lemma spot_inj [Subsingleton J] (j : J) : Function.Injective (spot q j).src := by
  intro x y h
  funext r k
  obtain rfl : j = k := Subsingleton.elim ..
  exact congrFun h r

-- Restrict to an arbitrary subset of indices.
section
variable {g : Grid}
variable (a : J → Shape g) (p : J → Prop)

open scoped Classical in
/-- The restriction of labels of the product shape to the coordinates satisfying `p`. -/
abbrev select : (Shape.pi a).Label →+ (Shape.pi (fun j : Subtype p => a j.val)).Label where
  toFun x i j := x i j.val
  map_zero' := rfl
  map_add' _ _ := rfl

open scoped Classical in
lemma select_on (j : Subtype p) :
    (select a p).comp (plant a j.val) = plant (fun j : Subtype p => a j.val) j := by
  apply AddMonoidHom.ext
  intro x
  funext r k
  change plant a j.val x r k.val = _
  obtain rfl|h := eq_or_ne k j
  · rw [plant_same,plant_same]
  · rw [plant_off _ _ _ _ (Subtype.val_injective.ne h), plant_off _ _ _ _ h]

open scoped Classical in
lemma select_off {j} (h : ¬p j) : (select a p).comp (plant a j) = 0 := by
  apply AddMonoidHom.ext
  intro x
  funext r k
  exact plant_off a j x r (k := k.val) (by rintro rfl; exact h k.property)

end

variable (p : J → Prop)
variable [DecidablePred p]

open scoped Classical in
/-- The part of `pi q` onto the product over coordinates satisfying `p`, given by restriction. -/
abbrev subpart : Part (pi q) (pi fun j : Subtype p => q j.val) where
  src := select _ p
  dst _ := select _ p
  wire
   | ⟨j,z⟩ => ⟨⟨j.val,z⟩, rfl, fun _ _ => rfl⟩
  square _ := rfl

open scoped Classical in
theorem compatible : Compatible (subpart q p) (subpart q (fun j => ¬p j)) where
  inj x y h := by
    funext r j
    by_cases hj : p j
    · exact congrFun (congrFun (congrArg Prod.fst h) r) ⟨j,hj⟩
    · exact congrFun (congrFun (congrArg Prod.snd h) r) ⟨j,hj⟩
  noise i := by
    rw [Deck.prod_eq,pi_mist,pi_mist,pi_mist,Deck.sum_map,Deck.sum_map,Deck.sum_map,
      add_comm,← Fintype.sum_subtype_add_sum_subtype p]
    let a j := (q j).dst i
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Deck.map_map,Deck.map_map]
      congr 1
      apply AddMonoidHom.ext
      intro x
      exact Prod.ext
        (DFunLike.congr_fun (select_off a (fun j => ¬p j) (not_not.mpr j.property)) x).symm
        (DFunLike.congr_fun (select_on a p j) x).symm
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Deck.map_map,Deck.map_map]
      congr 1
      apply AddMonoidHom.ext
      intro x
      exact Prod.ext
        (DFunLike.congr_fun (select_on a (fun j => ¬p j) j) x).symm
        (DFunLike.congr_fun (select_off a p j.property) x).symm

end Receipt
end OAI.NumberTheory.EllipticRank.Gate
