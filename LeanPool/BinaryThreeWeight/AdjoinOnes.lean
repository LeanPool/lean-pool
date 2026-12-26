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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Pi

/-! Binary weights and complementation by the all-one word. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.AdjoinOnes
open Finset Submodule
open scoped Pointwise

/-- Binary words indexed by the n coordinates. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2
/-- Binary linear subspaces of the word space of length n. -/
abbrev Code (n : ℕ) := Submodule (ZMod 2) (Word n)
/-- The number of nonzero coordinates of a binary word. -/
def wt {n : ℕ} (x : Word n) := hammingNorm x

private theorem complement {n : ℕ} (x : Word n) : wt x + wt (x + 1) = n := by
  have bit : ∀ a : ZMod 2, a + 1 ≠ 0 ↔ ¬ a ≠ 0 := by decide
  have hf : (univ.filter fun i => (x + 1) i ≠ 0) = univ.filter fun i => ¬ x i ≠ 0 := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.one_apply, bit]
  simpa only [wt, hammingNorm, hf, card_univ, Fintype.card_fin] using
    (card_filter_add_card_filter_not (s := univ) (fun i => x i ≠ 0))

end LeanPool.BinaryThreeWeight.AdjoinOnes
