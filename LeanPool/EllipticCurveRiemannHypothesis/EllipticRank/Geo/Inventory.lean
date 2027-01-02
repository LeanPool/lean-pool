/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Lights
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Booth
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Fraction

/-! # Cable and flash bricks of the stock -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise

variable {p : Stage}

open scoped Step

open scoped Classical in
/-- Indices of a pitch: a row and column, a `YID` word and a dust index. -/
abbrev Pitch (f : Step p) := (Fin f.r.R × Fin f.r.C) × f.r.YID × DustID p

open scoped Classical in
/-- Laser fuel label: batch, step, row and column in palette, y tile and subtile. -/
abbrev Flash (p : Stage) := Batch p × Σ f : Step p, Pitch f

open scoped Classical in
/-- Fuel provision for links, indexed by endpoints and active tag. -/
abbrev Cable (p : Stage) := Slot p × Slot p × Tag

open scoped Classical in
/-- The disjoint union of cables and flashes. -/
abbrev Label (p : Stage) := Cable p ⊕ Flash p

open scoped Classical in
/-- The brick obtained from the step's `light` data at the flash's layer, tile and grit. -/
def flashBrick (y : Flash p) :=
  y.2.1.light y.1.1.1 y.2.2.2.1 y.2.2.2.2

namespace Cable

open scoped Classical in
/-- Cable brick for these cells, if usable (otherwise dummy installed). -/
def plug (x z : Cell p.e.d) (a : Tag) : Brick p.e.d where
  active := a
  shift := z.tag - x.tag
  box := ⟨z.box.c - x.box.c, fun i => (z.z/x.z - 1) * x.box.w i⟩

open scoped Classical in
/-- The plug brick joining the booth of the cable's first component to the booth of its step. -/
def plugOf (y : Cable p) :=
  plug y.1.booth y.2.1.booth y.2.2

open scoped Classical in
/-- A fixed default brick built from the dust size. -/
def dummy (p : Stage) : Brick p.e.d :=
  ⟨1,(fun i => if i = 1 then 1 else 0),⟨0,fun _ => p.e.dust⟩⟩

open scoped Classical in
/-- The plug brick of the cable if it is good, and the dummy brick otherwise. -/
def box (y : Cable p) :=
  if GoodBrick p.e (plugOf y) then plugOf y else dummy p

open scoped Classical in
theorem good (y : Cable p) : GoodBrick p.e (box y) := by
  unfold box
  split
  · assumption
  · refine ⟨by simp [dummy], fun i => ?_, fun i => ?_, fun i => ?_, fun i => le_rfl⟩
    · simp only [dummy]
      split <;> grows
    · change |(0:ℝ)| ≤ _; grows
    · change _ ≤ p.e.dust; grows

open scoped Classical in
theorem zero (y : Cable p) : (box y).shift 0 = 0 := by
  unfold box
  split
  · simp [plugOf,plug,Slot.booth_zero]
  · simp [dummy]

end Cable

open scoped Classical in
/-- The brick of a label: `Cable.box` on cables and `flashBrick` on flashes. -/
def labelBrick : Label p → Brick p.e.d := Sum.elim Cable.box flashBrick

open scoped Classical in
/-- The finite stock. -/
abbrev Stage.stock (p : Stage) : Stock p.e.d where
  C := Set.range (@Slot.booth p)
  cell := Subtype.val
  Y := Label p
  brick := labelBrick
  slot := Slot p
  color x := ⟨x.booth,x,rfl⟩

open scoped Classical in
@[simp] theorem stock_place (x : Slot p) : p.stock.place x = x.booth := rfl

open scoped Classical in
theorem color_of {x z : Slot p} (e : z.booth = x.booth) : p.stock.color z = p.stock.color x :=
  Subtype.ext e

open scoped Classical in
theorem cable_eq (x z : Slot p) (a) (h : GoodBrick p.e (Cable.plug x.booth z.booth a)) :
    p.stock.brick (.inl (x,z,a) : Label p) = Cable.plug x.booth z.booth a :=
  ite_eq_left h

open scoped Classical in
@[simp] theorem flash_eq (y : Flash p) :
    p.stock.brick (.inr y : Label p) = flashBrick y := rfl

namespace Stage

open scoped Classical in
@[scoped lcash_rule lhs] theorem card_pitch (f : Step p) :
    (Fintype.card (Pitch f) : ℝ) ≤ p.e.zmin^10 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]
  have y : (Fintype.card f.r.YID : ℝ) ≤ p.e.zmin := card_pad_le (by grows)
  have d : (Fintype.card (DustID p) : ℝ) ≤ p.e.zmin := card_pad_le (by grows)
  grows [y,d]

open scoped Classical in
@[scoped lcash_rule lhs] theorem card_flash (p : Stage) :
    (Fintype.card (Flash p) : ℝ) ≤ p.e.zmin^500 := by
  rw [Fintype.card_prod]
  grows [card_sigma_le _ (@card_pitch p)]

open scoped Classical in
theorem fits (p : Stage) : Fits p.e p.stock where
  cells
    | ⟨_,x,rfl⟩ => x.booth_good
  bricks
    | .inl y => Cable.good y
    | .inr y => Step.light_good ..
  tag_h
    | ⟨_,x,rfl⟩ => x.booth_zero
  shift_h
    | .inl y => Cable.zero y
    | .inr y => y.2.1.i.stripe_zero
  inhabited := inferInstanceAs (Nonempty (Slot p))
  count_cell := by
    have h : Nat.card p.stock.C ≤ Nat.card (Slot p) :=
      Nat.card_le_card_of_surjective p.stock.color (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
    apply (Nat.cast_le (α:=ℝ)).mpr h |>.trans
    rw [Nat.card_eq_fintype_card]
    grows
  count_brick := by
    change (Nat.card (Label p) : ℝ) ≤ _
    rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fin]
    grows
  count_slot := by
    change (Nat.card (Slot p) : ℝ) ≤ _
    rw [Nat.card_eq_fintype_card]
    grows

end Stage
end OAI.NumberTheory.EllipticRank.Geo
