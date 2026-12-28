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

public import LeanPool.ShortBinaryCodes.LowDualDefs

/-! Multiplicities of sums of distinct coordinate positions.
Each unordered pair is represented in increasing order. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
open Finset
noncomputable section

open scoped Classical in
/-- Increasing pairs of positions whose two columns sum to a prescribed form. -/
def PairFibre {n : ℕ} (C : Space n) (a : Form C) :=
  univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ coord C p.1 + coord C p.2 = a)

/-- Every sum of two columns has at most one increasing pair of positions. -/
def DistinctSums {n : ℕ} (C : Space n) : Prop := ∀ a, (PairFibre C a).card ≤ 1

end
end LeanPool.ShortBinaryCodes.General.LowDual
