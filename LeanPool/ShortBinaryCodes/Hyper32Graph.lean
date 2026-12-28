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

public import LeanPool.ShortBinaryCodes.Hyper32Graph310
public import LeanPool.ShortBinaryCodes.Hyper32Graph311
public import LeanPool.ShortBinaryCodes.Hyper32Graph510
public import LeanPool.ShortBinaryCodes.Hyper32Graph511
public import LeanPool.ShortBinaryCodes.Hyper32Graph301

/-! Bounds on the five permutation groups. All 32 positions are counted. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32.Graph

theorem top_bound (i : Fin 5) :
    Group32.order (Hyper32.model i) ≤ Hyper32.limits i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact M310.upper
  · exact M311.upper
  · exact M510.upper
  · exact M511.upper
  · exact M301.upper

end LeanPool.ShortBinaryCodes.General.Hyper32.Graph
