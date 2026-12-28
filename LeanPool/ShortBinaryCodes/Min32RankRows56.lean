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

public import LeanPool.ShortBinaryCodes.Min32RankRows

/-! Checked subcode of the shifted exponent-5 model in dimension 6. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

namespace Test.Rows56

/-- Packed first 32 slots for the rank witness. -/
def w : ℕ :=
  (((0x42db24429a9a0c0c22d28788fa93afc60c59a60cd4188e426c5005c6b4112d88 <<< 768) +
    (0xf6ca09ca2e8b218496c3aa004e82824eb8488b846009a3cad841284e00000000 <<< 512)) +
    ((0x42db24429a9a0c0c22d28788fa93afc60c59a60cd4188e426c5005c6b4112d88 <<< 256) +
    0xf6ca09ca2e8b218496c3aa004e82824eb8488b846009a3cad841284e00000000))
/-- The coset representative selected by the second bit. -/
def u : ℕ := 0x90f9533a
/-- The coset representative selected by the first bit. -/
def v : ℕ := 0xc355cca5
/-- Coefficient mask of a slot in the ambient generator matrix. -/
def coeff := code 323 837 457 80 0 833 416

open scoped Classical in
private theorem mem (a : Slot) : digits (mask v u w a) ∈ model true := by
  have e : ∀ z : Slot, mask v u w z = word true (coeff z) := by decide +kernel
  rw [e]
  exact word_mem _ _

theorem checked : Checked (model true) false v u w where
  add := by decide +kernel
  inside := mem
  zero := by decide +kernel
  low := by decide +kernel

end Test.Rows56

end
end LeanPool.ShortBinaryCodes.General.Min32
