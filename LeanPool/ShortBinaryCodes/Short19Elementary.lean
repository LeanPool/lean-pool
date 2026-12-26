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

public import LeanPool.ShortBinaryCodes.Short13
public import LeanPool.ShortBinaryCodes.Shorten19
public import LeanPool.ShortBinaryCodes.ParentBound32

/-! The length-19 obstruction by shortening on six dependent coordinates. -/
public section
namespace LeanPool.ShortBinaryCodes.General.Shorten

theorem even_impossible (C : Space 19) (he : ∀ x : C, 2 ∣ wt x.val)
    (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val) (hk : Module.finrank (ZMod 2) C = 10) : False := by
  obtain ⟨R,even,h,k⟩ := shorter C he hd hk
  obtain ⟨E,hE,r⟩ := Parent32.restrict (k := 5) R k
  refine no_even_13 E (fun x => even ⟨x.val,hE x.property⟩) ?_ r
  intro x hx
  exact h ⟨x.val,hE x.property⟩ (fun e => hx (Subtype.ext (congrArg (fun y : R => y.val) e)))

end LeanPool.ShortBinaryCodes.General.Shorten
