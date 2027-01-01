/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gems.Catalog

/-! # Sizes and slots -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

/-- The number of slots in a slot list. -/
def SlotList.size (l : SlotList W) : ℕ := Fintype.card l.I

/-- The empty slot list. -/
@[implicit_reducible] def SlotList.nil (W : Type*) := ofFamily (Empty.elim : Empty → W)

variable (α) in
/-- A query: joint alphabet of a list of slots, requested reads at real depths.
Reads include each slot symbol at its specified start depth (`s`); `t` for the rest.
Block prices are gross (starts contribute too). -/
structure Block (P : Ports) where
  /-- The context over `α` indexing the slots of the block. -/
  c : Ctx α
  /-- The real start depth assigned to each slot index of the context `c`. -/
  s : c.I → ℝ
  /-- The test of type `Test P c.Ω` on the context, at whose depth slots not read at the start are
  read. -/
  t : Test P c.Ω

variable {K : Clock} {P : Ports}

/-- Price a block at a mode (`none`: cold; `some v`: hot at place `v`). -/
def Db.cost (p : Db α K) (v) (A : Block α (K.ports v)) : ℝ := p ⟨A.c, v, A.s, A.t⟩

namespace Block

/-- The slot list of the context of a block. -/
@[implicit_reducible] def slots (A : Block α P) : SlotList W := A.c.toSlotList

/-- Rename inputs. -/
@[implicit_reducible] def map (r : Rename α β) (A : Block α P) : Block β P :=
  ⟨r.ctx A.c, A.s, A.t⟩

/-- Two disjoint blocks priced jointly. -/
@[implicit_reducible] def prod (A B : Block α P) : Block α P where
  c := A.c.prod B.c
  s := Sum.elim A.s B.s
  t := A.t.pull Prod.fst + B.t.pull Prod.snd

/-- Many disjoint blocks priced jointly. -/
@[implicit_reducible] def pi [Fintype ι] (A : ι → Block α P) : Block α P where
  c := Ctx.pi fun i => (A i).c
  s j := (A j.1).s j.2
  t := ∑ i, (A i).t.pull (· i)

/-- Untouched block. -/
@[implicit_reducible] def noop (c : Ctx α) : Block α P := ⟨c, 0, 0⟩

/-- Empty. -/
@[implicit_reducible] def nil : Block α P := noop ((SlotList.nil W).ctx α)

end Block

end OAI.NumberTheory.EllipticRank.Gems
