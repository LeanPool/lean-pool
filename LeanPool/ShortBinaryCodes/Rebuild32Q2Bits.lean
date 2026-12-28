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

public import LeanPool.ShortBinaryCodes.Hit32Words

/-! Count four coordinate positions lying in exactly two minimum supports.
Masks use the two five-bit coefficient blocks of Hit32. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
open Odd32 (I idx)
noncomputable section

/-- Remove the least significant one twice. -/
def two (x : ℕ) : Bool :=
  let y := x &&& (x - 1)
  (y != 0) && ((y &&& (y - 1)) == 0)

/-- Exclude or include the last position, keeping the current intersection. -/
def tally (m : I → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, a => if k = 0 ∧ two a = true then 1 else 0
  | _ + 1, 0, a => if two a = true then 1 else 0
  | n + 1, k + 1, a => tally m n (k + 1) a + tally m n k (a &&& m (idx n))

/-- Each bit records a weight-twelve word containing the indicated coordinate. -/
abbrev bitSpec (m : I → ℕ) (l q : ℕ) :=
  ∀ a b i : I, (m i).testBit (Hit32.cell a b) =
    (decide (Odd32.pop (Hit32.bits l q a b) = 12) && (Hit32.bits l q a b).testBit i.val)

end
end LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
