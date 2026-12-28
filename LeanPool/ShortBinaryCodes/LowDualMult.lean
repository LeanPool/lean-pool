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

public import LeanPool.ShortBinaryCodes.LowDualWindow
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Column multiplicities and the strictly increasing part of a translation. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
open Finset
noncomputable section

variable {n : ℕ} (C : Space n)

open scoped Classical in
/-- The number of occurrences of this column functional, as an integer. -/
def mult (a : Form C) : ℤ := ((univ.filter fun i => coord C i = a).card : ℤ)

/-- Increase in multiplicity under translation. -/
def diff (f a : Form C) : ℤ := mult C (a+f) - mult C a

/-- Forms with strictly increased multiplicity are closed under addition. -/
def RisingClosed (f : Form C) : Prop :=
  ∀ a b, 0 < diff C f a → 0 < diff C f b → 0 < diff C f (a+b)

/-- Translation increases each multiplicity by at most one. -/
def Bounded (f : Form C) : Prop := ∀ a, diff C f a ≤ 1

end
end LeanPool.ShortBinaryCodes.General.LowDual
