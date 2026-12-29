/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Cat.Shape

/-! Shape domain inclusions -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Shape

variable {k : Kinds} {s t : Shape k}

theorem dom_le_all (s : Shape k) (rw : Bool) : s.dom rw ≤ s.all rw where
  toSubdom := le_refl (s.wall rw)
  allows := id
  node n := n.face

theorem Fits.all_le (rw : Bool) (h : s.Fits t) : s.all rw ≤ t.all rw where
  toSubdom := h.wall_le rw
  allows a := Allows.mono a h
  node n := IsFace.mono_fits n h

theorem dom_rat_le (s : Shape k) (rw : Bool) : s.dom false ≤ s.dom rw where
  toSubdom := s.wall_rat_le rw
  allows := id
  node := id

theorem dom_le_real (s : Shape k) (rw : Bool) : s.dom rw ≤ s.dom true where
  toSubdom := s.wall_le_real rw
  allows := id
  node := id

theorem all_rat_le (s : Shape k) (rw : Bool) : s.all false ≤ s.all rw where
  toSubdom := s.wall_rat_le rw
  allows := id
  node := id

theorem all_le_real (s : Shape k) (rw : Bool) : s.all rw ≤ s.all true where
  toSubdom := s.wall_le_real rw
  allows := id
  node := id

end OAI.NumberTheory.BSD.RADCOM.C05.Shape
