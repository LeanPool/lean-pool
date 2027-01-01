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

public import LeanPool.ShortBinaryCodes.Edge32Hit3
public import LeanPool.ShortBinaryCodes.Hit32Geometry
public import LeanPool.ShortBinaryCodes.Rebuild32Across
public import LeanPool.ShortBinaryCodes.Rebuild32Span

/-!
The crossing permutation matches the even subcodes. Restriction to this
layer preserves the hitting condition since the tested weight is 20.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Edge32.Y5
open Hit32 Mark32 Rebuild32 Sharp32
noncomputable section

/-- Read the marked count through the permutation of the even subcodes. -/
theorem hits_four : Hit32.transversals (Mark32.rep (true,2)) = 10085 := by
  have same := Hit32.invariant
    (C := Submodule.span _ (low (Mark32.rep (false, 2))))
    (E := Submodule.span _ (low (Mark32.rep (true, 2)))) (by
      refine ⟨crossPerm, fun w => ?_⟩
      change _ ↔ pull crossPerm w ∈ _
      rw [span_low _ (Mark32.valid _), span_low _ (Mark32.valid _), pull_weight]
      exact and_congr_left (across_even w))
  refine Eq.trans ?_ Y3.hits_four
  convert same.symm using 1
  all_goals
    unfold transversals
    congr 2
    funext s
    simp only [hits, Subtype.forall, span_low _ (Mark32.valid _)]
    apply propext
    apply forall_congr'
    intro w
    by_cases h : wt w = 20 <;> simp [h]

end
end LeanPool.ShortBinaryCodes.General.Edge32.Y5
