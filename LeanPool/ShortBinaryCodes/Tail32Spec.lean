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

public import LeanPool.ShortBinaryCodes.Mark32Radius

/-! A local condition on the last two distance layers after clearing a mark. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32

/-- Far vectors admit a word leaving at most one discrepancy after complement and clearing. -/
def Tail (C : Space 32) : Prop :=
  ∀ i : Fin 32, Pin32.uncovered C i → ∀ y : W,
    (∀ x : C, 11 ≤ wt (x.val + y)) →
      ∃ x : C, wt (Pin32.clear i (x.val + y + ones)) ≤ 1

end LeanPool.ShortBinaryCodes.General.Bisect32
