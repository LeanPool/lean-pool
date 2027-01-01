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

public import LeanPool.BinaryThreeWeight.Arbitrary
public import LeanPool.BinaryThreeWeight.ComplementTransfer

/-! The length-48 self-complementary bound requires no coordinate symmetry. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight

open scoped Classical in
/-- At length 48 the divisible interval condition is exactly the three-weight restriction. -/
theorem interval_iff (C : Code) :
    AdjoinOnes.Interval 20 4 C ↔ AllowedWeights C := by
  constructor
  · intro h x hx
    obtain ⟨l, r, v⟩ := h x.val x.property (fun e => hx (Subtype.ext e))
    change AdjoinOnes.wt x.val = 20 ∨ AdjoinOnes.wt x.val = 24 ∨ AdjoinOnes.wt x.val = 28
    omega
  intro h x hx nz
  have e := h ⟨x, hx⟩ (fun a => nz (congrArg Subtype.val a))
  change AdjoinOnes.wt x = 20 ∨ AdjoinOnes.wt x = 24 ∨ AdjoinOnes.wt x = 28 at e
  omega

open scoped Classical in
/--
The maximum dimension is nine for doubly even binary codes of length 48 containing the all-one
word with minimum distance at least 20.
-/
theorem maximum_self_complementary_arbitrary :
    IsGreatest {k : ℕ | ∃ C : Code, (1 : Word) ∈ C ∧
      (∀ x ∈ C, x ≠ 0 → 20 ≤ weight x ∧ 4 ∣ weight x) ∧
      Module.finrank (ZMod 2) C = k} 9 := by
  have e : IsGreatest {k : ℕ | ∃ C : Code, AdjoinOnes.Interval 20 4 C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
    simp only [interval_iff]
    exact maximum_arbitrary_columns
  have h := AdjoinOnes.maximum_transfer (n := 48) (d := 20) (q := 4)
    (by decide) (by decide) (by decide) (by decide) _ e
  obtain ⟨D, ⟨one, w⟩, dim⟩ := h.1
  refine ⟨⟨D, one, w, dim⟩, ?_⟩
  rintro _ ⟨C, a, b, rfl⟩
  exact h.2 ⟨C, ⟨a, b⟩, rfl⟩

end LeanPool.BinaryThreeWeight
