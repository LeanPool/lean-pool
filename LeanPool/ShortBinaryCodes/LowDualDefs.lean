/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Universal

/-! Column forms, translation periods, and words below half the length. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
noncomputable section

variable {n : ℕ}

/-- Linear functionals on a binary code. -/
abbrev Form (C : Space n) := C →ₗ[ZMod 2] ZMod 2

/-- The column functional for the given position. -/
def coord (C : Space n) (i : Fin n) : Form C where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Translation by this form takes the column support into itself. -/
def Period (C : Space n) (f : Form C) : Prop :=
  ∀ i, ∃ j, coord C i + f = coord C j

/-- Words whose weights are strictly less than half the length. -/
def low (C : Space n) : Set C := {x : C | 2 * wt x.val < n}

end
end LeanPool.ShortBinaryCodes.General.LowDual
