/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Charge.Card
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Fan.Base

/-! # Shows: notes and hits -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum

variable {K : Type} [Field K]
variable {α β ξ : Type}

/-- One record over an alphabet. -/
structure Note (α : Type) where
  /-- The base point of the note. -/
  p : Fan.Base
  /-- The type of values read by the note. -/
  Y : Type
  /-- The function reading each letter of the alphabet. -/
  read : α → Y

/-- The note with its reading composed with `g`. -/
def Note.pre (g : β → α) (n : Note α) : Note β :=
  ⟨n.p, n.Y, n.read ∘ g⟩

/-- Disjoint outputs for two given fresh symbols. -/
def Note.Apart (n : Note (α × ξ)) (a b : ξ) : Prop :=
  ∀ x y : α, n.read (x,a) ≠ n.read (y,b)

/-- One matrix observation over an alphabet. -/
structure Hit (K : Type) [Field K] (α : Type) where
  /-- The charge card of the hit, required to be good. -/
  card : Charge.Card K
  good : card.Good
  /-- The map sending letters to the card's alphabet `X`. -/
  sym : α → card.X
  /-- The column site in the base. -/
  col : Fan.Base
  /-- The row site in the base, at distance `card.H` from the column. -/
  row : Fan.Base
  width : dist col row = card.H

/-- The hit with its symbol composed with `g`. -/
def Hit.pre (g : β → α) (h : Hit K α) : Hit K β :=
  { h with sym := h.sym ∘ g }

/-- A submission under packet(s) with joint alphabet `α`.
`ξ` is the fresh alphabet. Use finite nonempty `α`, `ξ`. -/
structure Show (K : Type) [Field K] (α ξ : Type) where
  /-- The finite index type of the hits. -/
  I : Type
  /-- The finite index type of the notes. -/
  J : Type
  [manyI : Fintype I]
  [manyJ : Fintype J]
  /-- The matrix observation over the fresh alphabet at each hit index. -/
  hit : I → Hit K ξ
  /-- The record over the joint alphabet at each note index. -/
  note : J → Note (α × ξ)
  separate (a b : ξ) (hne : a ≠ b) : ∃ j, (note j).Apart a b

attribute [instance] Show.manyI Show.manyJ

/-- Total budget for archimedean height excess at scale 1. -/
def Show.charge (q : Show K α ξ) : ℝ :=
  ∑ i, (q.hit i).card.budget

end OAI.NumberTheory.BSD.RADCOM.Rostrum
