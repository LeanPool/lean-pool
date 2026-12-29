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

public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check32
public import LeanPool.ShortBinaryCodes.Hit32Mask

/-!
Weight-20 transversals for exponent 3, mark 2. Each coefficient pair
selects a word from the marked tables. Use the same slot map as the
checker, so the certificate needs no unmarked table or ordering convention.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Edge32.Y3
open Rebuild32.Q2.Check32 (linear quadratic words)
noncomputable section

/-- Candidate bits for weight-20 words that vanish at the given coordinate. -/
private def missed (i : Odd32.I) : ℕ :=
  let slots := List.finRange 32
  let marked := slots.flatMap fun a =>
    slots.filterMap fun b =>
      let w := Hit32.bits linear quadratic a b
      if Odd32.pop w == 20 then some (w, 1 <<< Hit32.cell a b) else none
  marked.foldl (fun acc entry =>
    if entry.1.testBit i.val then acc else acc ||| entry.2) 0

private theorem correct : Hit32.bitSpec missed linear quadratic := by decide +kernel

/-- Count four-sets hitting all weight-20 supports of this marked representative. -/
theorem hits_four : Hit32.transversals (Mark32.rep (false,2)) = 10085 := by
  rw [Hit32.compute words correct]
  decide +kernel

end
end LeanPool.ShortBinaryCodes.General.Edge32.Y3
