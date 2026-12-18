/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.SetTheory.Ordinal.Basic

/-! # Natural parameter layout -/

@[expose] public section

namespace AEC
section

universe u

/-- **Definition 6.2.** A natural parameter layout: finitely many slots, a finite ordered set of
colors, and the monotonicity property that increasing the ordinal lengths of the unfrozen slots
embeds the layout and preserves the designated parameter terms. -/
structure NaturalParameterLayout where
  /-- The positions used to arrange the base parameters. -/
  Slot : Type u
  slotFinite : Finite Slot
  /-- The colors whose order determines the layout. -/
  Color : Type u
  colorFinite : Finite Color
  /-- The order in which color classes occur in the layout. -/
  colorOrder : LinearOrder Color
  /-- The positions already fixed by the base parameters. -/
  frozen : Set Slot
  /-- A lengthening preserves the designated parameter terms. -/
  embeds : (Slot → _root_.Ordinal.{u}) → (Slot → _root_.Ordinal.{u}) → Prop
  mono : ∀ len len' : Slot → _root_.Ordinal.{u},
    (∀ s, s ∈ frozen → len s = len' s) →
    (∀ s, s ∉ frozen → len s ≤ len' s) →
    embeds len len'

end
end AEC
