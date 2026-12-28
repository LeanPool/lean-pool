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

/-! Checked subcode of the shifted exponent-5 model in dimension 7. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

namespace Test.Rows57

/-- Packed first 32 slots for the rank witness. -/
def w : ℕ :=
  (((0x818ee8e799f069ff84b77bb79cc9faaf0096f09918e8718105af63c91dd1e2d1 <<< 768) +
    (0x841db8219c63393981242b71995aaa690505a05f1d7b2147003c330f1842b217 <<< 512)) +
    ((0x99cc5af081b2dbe89cf5c9a0848b48b818d4428e00aac3961dedd1de059350c6 <<< 256) +
    0x9c5f0a3684218b2e996699668118187e1d47124805399350187e811800000000))
/-- The coset representative selected by the second bit. -/
def u : ℕ := 0x8887d222
/-- The coset representative selected by the first bit. -/
def v : ℕ := 0x7e18e77e
/-- Coefficient mask of a slot in the ambient generator matrix. -/
def coeff := code 898 260 905 401 673 195 897

open scoped Classical in
private theorem mem (a : Slot) : digits (mask v u w a) ∈ model true := by
  have e : ∀ z : Slot, mask v u w z = word true (coeff z) := by decide +kernel
  rw [e]
  exact word_mem _ _

theorem checked : Checked (model true) true v u w where
  add := by decide +kernel
  inside := mem
  zero := by decide +kernel
  low := by decide +kernel

end Test.Rows57

end
end LeanPool.ShortBinaryCodes.General.Min32
