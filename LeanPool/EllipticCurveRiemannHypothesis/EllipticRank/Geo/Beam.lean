/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Pad
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Balance

/-! # Strands and west and east tests -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise

variable {p : Stage}

open Rise
namespace Step
variable (f : Step p)

open scoped Classical in
/-- The bypass/phase strand shared in a beam. -/
abbrev Strand := f.r.Pass × Phase p

open scoped Classical in
/-- The pass of the node's tape together with its phase. -/
def strand (x : Node p) : f.Strand := (f.pass x.tape,x.phase)

open scoped Classical in
/-- Active digit. -/
def digit (x : Node p) := f.a.read x.tape

open scoped Classical in
theorem strand_eq {x z : Node p} (hx : x.s = f.s) (hz : z.s = f.t) :
    f.strand x = f.strand z ↔
      f.a.wipe x.tape = f.a.wipe z.tape ∧ x.phase = z.phase := by
  rw [strand,strand,Prod.mk.injEq,f.pass_eq (hx ▸ x.on) (hz ▸ z.on)]

open scoped Classical in
theorem across {x z : Node p} {σ : Design p}
    (hx : f.testX σ x) (hz : f.testZ σ z) (h : f.strand x = f.strand z) :
    f.a.wipe x.tape = f.a.wipe z.tape ∧ x.phase = z.phase :=
  (f.strand_eq hx.1.1 hz.1.1).mp h

section
variable (b : Batch p)

open scoped Classical in
/-- Label. -/
def fuel (v : Pitch f) : Label p := .inr (b,⟨f,v⟩)

open scoped Classical in
theorem fuel_inj : Function.Injective (f.fuel b) := by
  intro x y h; simpa [fuel] using h

end

end Step

open scoped Classical in
/-- Slot is a stage slot in batch. -/
def Batch.Owns (b : Batch p) (x : Slot p) := x = stageSlot b x.node

namespace Batch

variable {b c : Batch p} {x : Slot p}

open scoped Classical in
theorem Owns.false (h : b.Owns x) : x.house = false := by rw [show x = _ from h]; rfl

open scoped Classical in
theorem Owns.booth (h : b.Owns x) :
    p.stock.place x = x.node.s.booth b.1.1 x.node.grid :=
  congrArg p.stock.place h

open scoped Classical in
theorem Owns.tag (h : b.Owns x) : (p.stock.place x).tag = x.node.s.paint := by
  rw [h.booth]; rfl

open scoped Classical in
theorem Owns.unique (h : b.Owns x) (g : c.Owns x) : b = c :=
  congrArg Prod.fst (Sum.inr.inj (Eq.trans (Eq.symm h) g))

open scoped Classical in
theorem owns (b : Batch p) (u : Node p) : b.Owns (stageSlot b u) := rfl

end Batch

namespace Step

variable (f : Step p) (σ : Design p) (b : Batch p)

open scoped Classical in
/-- The condition that the batch owns slot `x` and its node passes the `X` test. -/
def west (x : Slot p) := b.Owns x ∧ f.testX σ x.node
open scoped Classical in
/-- The condition that the batch owns slot `x` and its node passes the `Z` test. -/
def east (x : Slot p) := b.Owns x ∧ f.testZ σ x.node

open scoped Classical in
/-- Support pattern of the activation test within this batch: retained
slots at given column and row, keeping bypass and phase. -/
structure Passes (x : Slot p) (y : Label p) (z : Slot p) : Prop where
  left : f.west σ b x
  right : f.east σ b z
  shared : f.strand x.node = f.strand z.node
  address : ∃ v : Pitch f, y = f.fuel b v ∧
    f.digit x.node = v.1.2.val ∧ f.digit z.node = v.1.1.val

open scoped Classical in
/-- Test piece in one batch. -/
def beam : Piece p.stock where
  xs := {x | f.west σ b x}
  ys := Set.range (f.fuel b)
  zs := {x | f.east σ b x}
  edge := f.Passes σ b

open scoped Classical in
theorem beam_good : (f.beam σ b).Good where
  x h := h.left
  z h := h.right
  y h := by
    obtain ⟨v,e,-⟩ := h.address
    exact ⟨v,e.symm⟩
  tags := by
    rintro x y z ⟨⟨ox,wx⟩,⟨oz,ez⟩,-,v,rfl,-⟩ i
    rw [ox.tag,oz.tag,wx.1.1,ez.1.1, f.paint,Pi.add_apply, add_sub_cancel_left]
    rfl

open scoped Classical in
theorem beam_split : Piece.Split (f.beam σ) where
  x h g := h.1.unique g.1
  z h g := h.1.unique g.1
  y := by
    rintro b c y ⟨v,rfl⟩ ⟨w,h⟩
    exact (congrArg Prod.fst (Sum.inr.inj h)).symm

end Step
end OAI.NumberTheory.EllipticRank.Geo
