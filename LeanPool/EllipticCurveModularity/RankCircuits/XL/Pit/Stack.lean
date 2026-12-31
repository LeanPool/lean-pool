/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Pit.Rotor
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Pit.Pave

/-! # Weighted tiles attached to a rotor -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Rotor
open Wash

variable {E : Face p} (R : Rotor E)

open scoped Classical in
/-- The weight that is `0` if the index is `Ice` and `1` otherwise. -/
def wy (i : Idx) : ℕ := if R.Ice i then 0 else 1
open scoped Classical in
/-- The weight `8 - R.wy i`. -/
def wx (i : Idx) : ℕ := 8 - R.wy i
open scoped Classical in
/-- The weight equal to `14` at index `0` and `20 - R.wx 1` otherwise. -/
def ww (i : Idx) : ℕ := if i = 0 then 14 else 20 - R.wx 1

open scoped Classical in
lemma wy_max (i) : R.wy i ≤ 1 := by unfold wy; split <;> decide
open scoped Classical in
lemma wx_min (i) : 7 ≤ R.wx i := by have := R.wy_max i; unfold wx; omega
open scoped Classical in
lemma wx_max (i) : R.wx i ≤ 8 := Nat.sub_le ..
open scoped Classical in
lemma ww_min (i) : 12 ≤ R.ww i := by have := R.wx_max 1; unfold ww; split <;> omega
open scoped Classical in
lemma budget_up (i) : R.wx i + R.wy i = 8 := by have := R.wy_max i; unfold wx; omega
open scoped Classical in
lemma budget_down : R.wx 1 + R.ww 1 = 20 := by
  have := R.wx_max 1
  rw [ww,ite_eq_right one_ne_zero]
  omega

open scoped Classical in
/-- The index `i` keeps its `y` slot: it is not `Ice`, and `i ≠ 1` unless `E.NorthRow` holds. -/
def KeepY (i : Idx) := (i ≠ 1 ∨ E.NorthRow) ∧ ¬ R.Ice i
open scoped Classical in
/-- The index `i` keeps its `w` slot: `i ≠ 1` unless `E.SouthRow` holds. -/
def KeepW (E : Face p) (i : Idx) := i ≠ 1 ∨ E.SouthRow

open scoped Classical in
/-- The type of variable slots: all `x` indices together with the kept `y` and `w` indices. -/
abbrev Slot := Idx ⊕ (Subtype R.KeepY ⊕ Subtype (KeepW E))
open scoped Classical in
/-- The condition attached to a row label: `NorthRow` for `true`, `SouthRow` for `false`. -/
def RowTag (E : Face p) : Bool → Prop | true => E.NorthRow | false => E.SouthRow
open scoped Classical in
/-- The row labels whose row condition holds. -/
abbrev Rows (E : Face p) := Subtype (RowTag E)

open scoped Classical in
/-- The `x` slot at index `i`. -/
def x (i : Idx) : R.Slot := .inl i
open scoped Classical in
/-- The `y` slot at a kept index `i`. -/
def y (i : Idx) (h : R.KeepY i) : R.Slot := .inr (.inl ⟨i,h⟩)
open scoped Classical in
/-- The `w` slot at a kept index `i`. -/
def w (i : Idx) (h : KeepW E i) : R.Slot := .inr (.inr ⟨i,h⟩)

open scoped Classical in
/-- The positive weight on slots given by `wx`, `wy` and `ww`. -/
def weight : Weight R.Slot where
  val := Sum.elim R.wx (Sum.elim (fun i => R.wy i) (fun i => R.ww i))
  pos := by
    rintro (i | (i | i))
    · exact lt_of_lt_of_le (by decide) (R.wx_min _)
    · change 0 < R.wy i
      rw [wy,ite_eq_right i.property.2]; decide
    · exact lt_of_lt_of_le (by decide) (R.ww_min _)

open scoped Classical in
lemma space : Nat.card R.Slot ≤ (E.r.h0 + 3) + Nat.card (Rows E) := by
  suffices Nat.card (Subtype R.KeepY) + Nat.card (Subtype (KeepW E)) ≤
      E.r.h0 + 1 + Nat.card (Rows E) by
    rw [Nat.card_sum,Nat.card_sum,Nat.card_fin]
    omega
  have count {ι : Type} [Fintype ι] (P : ι → Prop) : Nat.card (Subtype P) =
      ∑ i, if P i then 1 else 0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
  have room (a : ¬ R.Ice 0) (b : ¬ R.Ice 1) : 1 ≤ E.r.h0 :=
    R.room (Fin.forall_fin_two.mpr ⟨a,b⟩)
  have := R.no_ice_one
  rw [Rows,count,count,count,Fin.sum_univ_two,Fin.sum_univ_two,Fintype.sum_bool]
  simp [KeepY,KeepW,RowTag]
  grind

open scoped Classical in
/-- The word that is empty if `i` is `Ice` and otherwise the single letter `y i`. -/
def tail (n : E.NorthRow) (i : Idx) : Word R.Slot :=
  if h : R.Ice i then [] else [some (R.y i ⟨.inr n,h⟩)]

open scoped Classical in
/-- The rewriting tile attached to each available row. -/
def tile : Rows E → Tile R.Slot
  | ⟨true,h⟩ => ⟨R.x 0,R.tail h 0,some (R.x 1) :: R.tail h 1⟩
  | ⟨false,h⟩ => ⟨R.w 0 (.inr h),[none],[some (R.x 1),some (R.w 1 (.inr h))]⟩

open scoped Classical in
/-- The row, if any, associated with a letter of the alphabet `Option R.Slot`. -/
def tag : Option R.Slot → Option Bool
  | some (.inl i) => if i = 0 then some true else none
  | some (.inr (.inl i)) => if i.val = 0 then some true else none
  | some (.inr (.inr i)) => if i.val = 0 then some false else none
  | none => some false

open scoped Classical in
lemma tag_left (j) : ∀ a ∈ (R.tile j).left, R.tag a = some j.val := by
  rcases j with ⟨(_ | _),h⟩
  · simp [tile,Tile.left,w,tag]
  · by_cases t : R.Ice 0 <;> simp [tile,Tile.left,tail,t,x,y,tag]

open scoped Classical in
lemma tag_right (j) : ∀ a ∈ (R.tile j).right, R.tag a = none := by
  rcases j with ⟨(_ | _),h⟩
  · simp [tile,x,w,tag]
  · by_cases t : R.Ice 1 <;> simp [tile,tail,t,x,y,tag]

open scoped Classical in
/-- The system of row tiles, with each marked letter identifying its row. -/
def floor : Floor R.Slot (Rows E) where
  tile := R.tile
  once := by
    rintro ⟨(_ | _),h⟩
    · simp [tile]
    · by_cases t : R.Ice 0 <;> simp [tile,tail,t,x,y]
  unique hi hj := Subtype.ext (Option.some.inj ((R.tag_left _ _ hi).symm.trans (R.tag_left _ _ hj)))
  apart hi hj := by simpa using (R.tag_left _ _ hi).symm.trans (R.tag_right _ _ hj)

end Rotor
end OAI.NumberTheory.RankCircuits.XL.Pit
