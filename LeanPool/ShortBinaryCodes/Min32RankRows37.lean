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

/-! Checked subcode of the shifted exponent-3 model in dimension 7. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

namespace Test.Rows37

/-- Packed first 32 slots for the rank witness. -/
def w : ℕ :=
  (((0xc6c95faf82418db1e4284e7da0a09c63c6c6fa05824e281be427ebd7a0af39c9 <<< 768) +
    (0xe2e27b7ba66aa965c0036aa9848bb8b7e2edded1a6650ccfc00ccf0384841d1d <<< 512)) +
    ((0x424d42b206c590ac60ac53602424817e4242e71806ca350660a3f6ca242b24d4 <<< 256) +
    0x6666666622eeb478448777b4000fa5aa6669c3cc22e111d24488d21e00000000))
/-- The coset representative selected by the second bit. -/
def u : ℕ := 0x60ca3a90
/-- The coset representative selected by the first bit. -/
def v : ℕ := 0xdbd424d4
/-- Coefficient mask of a slot in the ambient generator matrix. -/
def coeff := code 897 645 263 408 680 200 392

open scoped Classical in
private theorem mem (a : Slot) : digits (mask v u w a) ∈ model false := by
  have e : ∀ z : Slot, mask v u w z = word false (coeff z) := by decide +kernel
  rw [e]
  exact word_mem _ _

theorem checked : Checked (model false) true v u w where
  add := by decide +kernel
  inside := mem
  zero := by decide +kernel
  low := by decide +kernel

end Test.Rows37

end
end LeanPool.ShortBinaryCodes.General.Min32
