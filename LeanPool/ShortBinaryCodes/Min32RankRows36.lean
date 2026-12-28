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

/-! Checked subcode of the shifted exponent-3 model in dimension 6. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

namespace Test.Rows36

/-- Packed first 32 slots for the rank witness. -/
def w : ℕ :=
  (((0x474721210a93a039cf950ca982418db1c0036aa98dd7ebb148d147210505c639 <<< 768) +
    (0x4242e7180f966600ca90ca9087444b88c506ac9088d22d884dd4811800000000 <<< 512)) +
    ((0x474721210a93a039cf950ca982418db1c0036aa98dd7ebb148d147210505c639 <<< 256) +
    0x4242e7180f966600ca90ca9087444b88c506ac9088d22d884dd4811800000000))
/-- The coset representative selected by the second bit. -/
def u : ℕ := 0x690fff66
/-- The coset representative selected by the first bit. -/
def v : ℕ := 0xb4778744
/-- Coefficient mask of a slot in the ambient generator matrix. -/
def coeff := code 838 330 656 546 0 961 642

open scoped Classical in
private theorem mem (a : Slot) : digits (mask v u w a) ∈ model false := by
  have e : ∀ z : Slot, mask v u w z = word false (coeff z) := by decide +kernel
  rw [e]
  exact word_mem _ _

theorem checked : Checked (model false) false v u w where
  add := by decide +kernel
  inside := mem
  zero := by decide +kernel
  low := by decide +kernel

end Test.Rows36

end
end LeanPool.ShortBinaryCodes.General.Min32
