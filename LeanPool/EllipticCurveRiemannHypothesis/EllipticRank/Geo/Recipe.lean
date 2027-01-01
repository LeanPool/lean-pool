/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Glide
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Reel

/-! # Recipe tables and paths -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise

variable {p : Stage}

open scoped Classical in
/-- Phase shift (none = no transition) specified by flash label and the two digits in travel order.
-/
abbrev Recipe (p : Stage) := Flash p → ℕ → ℕ → Option ℤ

open scoped Classical in
/-- The tape of the node of a slot. -/
abbrev Slot.tape (x : Slot p) := x.node.tape
open scoped Classical in
/-- The phase of the node of a slot. -/
abbrev Slot.ph (x : Slot p) := x.node.phase

namespace Recipe

open scoped Classical in
/-- Raw one-step slot path condition for label: matching ID, batch and states,
unchanged bypass. No checks here on phase, grid or whether transition used. -/
structure Path (f : Step p) (x : Slot p) (y : Flash p) (z : Slot p) : Prop where
  valid : y.Valid f
  src : Resident y.1 f.s x
  dst : Resident y.1 f.t z
  wipe : f.a.wipe x.tape = f.a.wipe z.tape

open scoped Classical in
/-- Desired phase transition determined by label and digits. -/
def jump (r : Recipe p) (f : Step p) (x : Slot p) (y : Flash p) (z : Slot p) :=
  r y (f.a.read x.tape) (f.a.read z.tape)

open scoped Classical in
/-- Recipe gate on a step. Uses all labels with matching ID; all grid-cell
pairs included at a transition. -/
def table (r : Recipe p) (f : Step p) : p.stock.Table :=
  fun z x => Sum.elim (fun _ => 0) fun y =>
    if Path f x y z then turn (r.jump f x y z) x.ph z.ph else 0

variable {r : Recipe p} {f : Step p} {x z : Slot p} {y : Flash p}

open scoped Classical in
@[simp] theorem inl (y : Cable p) : r.table f z x (.inl y) = 0 := rfl

open scoped Classical in
theorem inr : r.table f z x (.inr y) =
    if Path f x y z then turn (r.jump f x y z) x.ph z.ph else 0 := rfl

open scoped Classical in
theorem Path.table (h : Path f x y z) (r : Recipe p) :
    r.table f z x (.inr y) = turn (r.jump f x y z) x.ph z.ph := ite_eq_left h

open scoped Classical in
theorem path (h : r.table f z x (.inr y) ≠ 0) : Path f x y z := by
  by_contra e
  exact h (ite_eq_right e)

open scoped Classical in
theorem table_ne : r.table f z x (.inr y) ≠ 0 ↔
    Path f x y z ∧ turn (r.jump f x y z) x.ph z.ph ≠ 0 := by simp [inr]

open scoped Classical in
theorem edge {v : Label p} (h : r.table f z x v ≠ 0) :
    ∃ y : Flash p, v = .inr y ∧ Path f x y z ∧
      ∃ a, r.jump f x y z = some a ∧ z.ph = spin a x.ph := by
  cases v
  · simp at h
  rw [table_ne,turn_ne] at h
  exact ⟨_,rfl,h⟩

open scoped Classical in
theorem gate (r : Recipe p) (f : Step p) : Gate p.stock (r.table f) where
  trit z x
    | .inl _ => by simp
    | .inr y => by
        rw [inr]
        split
        · exact turn_trit
        · simp
  tags h := by
    obtain ⟨y,rfl,k,-⟩ := edge h
    exact k.valid.tags k.src k.dst

open scoped Classical in
theorem Path.pass (h : Path f x y z) : f.pass x.tape = f.pass z.tape :=
  (f.pass_eq (h.src.2 ▸ x.node.on) (h.dst.2 ▸ z.node.on)).mpr h.wipe

end Recipe
end OAI.NumberTheory.EllipticRank.Geo
