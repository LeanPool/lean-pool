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

public import LeanPool.ShortBinaryCodes.Cubic31
public import LeanPool.ShortBinaryCodes.Puncture17
public import LeanPool.ShortBinaryCodes.Pack31
public import LeanPool.ShortBinaryCodes.Reset31

/-! Distance alone forces the three weights in dimension ten.
There is no parity or projectivity hypothesis. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Base31

open scoped Classical in
theorem forced (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) :
    ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20 := by
  apply reset31 _ C hd hk
  apply even31
  · intro R h k inst
    exact Base17.residual R h k
  · intro D h inst
    refine le_trans (le_of_eq (congrArg Finset.card ?_)) (pairs24 D h)
    ext x
    simp only [Finset.mem_filter, light]

end LeanPool.ShortBinaryCodes.General.Base31
