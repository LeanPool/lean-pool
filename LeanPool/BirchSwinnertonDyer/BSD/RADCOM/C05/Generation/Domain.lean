/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.WorldBasic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Restrict

/-! Real two-kind domains, all faces or just empty. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Generation

open Sheet

open scoped Classical in
/-- Wall domain. -/
abbrev wd (k : Kinds) (s : Finset ℕ) := k.dom s true

open scoped Classical in
/-- Grid domain. -/
abbrev gd (k : Kinds) (s : Finset ℕ) : GridDom where
  toWallDom := wd k s
  Allows := k.Allows s
  Node := (wd k s).IsFace

open scoped Classical in
/-- Empty-face restriction. -/
abbrev floorD (k : Kinds) (s : Finset ℕ) : GridDom :=
  { gd k s with Node := (· = ∅) }

variable {k : Kinds} {s t : Finset ℕ}

open scoped Classical in
theorem wd_closed : (wd k s).Closed := k.dom_closed s true

open scoped Classical in
theorem marked : (wd k s).MarkClosed (k.Allows s) where
  zero := .zero
  add := Kinds.Allows.add
  valid := Kinds.Valid.add_mark

open scoped Classical in
theorem closed : (gd k s).Closed :=
  ⟨wd_closed, Kinds.Allows.zero, Kinds.Allows.add, Kinds.Valid.add_mark⟩

open scoped Classical in
theorem floor_closed : (floorD k s).Closed :=
  ⟨wd_closed, Kinds.Allows.zero, Kinds.Allows.add, Kinds.Valid.add_mark⟩

open scoped Classical in
theorem empty : (wd k s).IsFace ∅ := (wd k s).isFace_empty

open scoped Classical in
theorem floor_le : floorD k s ≤ gd k s :=
  ⟨show wd k s ≤ wd k s from le_rfl, fun a => a,
    fun (e : _ = ∅) => e.symm ▸ empty⟩

open scoped Classical in
theorem gd_mono (h : s ⊆ t) : gd k s ≤ gd k t :=
  ⟨k.dom_mono true h, fun a => a.mono h, fun a => a.kmono h⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Generation
