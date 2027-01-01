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

public import LeanPool.ShortBinaryCodes.Min31Counts
public import LeanPool.ShortBinaryCodes.Min31Project
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rank-independent criterion for generation by words below half the length. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
open Finset
noncomputable section

variable {n : ℕ} (C : Space n)

open scoped Classical in
theorem slice_discriminant (b : ℤ) (wide : ∀ x : C, 2 * (wt x.val : ℤ) ≤ n + b)
    (f : Form C) (ne : f ≠ 0) (h : Kills C f) :
    4 * ((n : ℤ) - 2 * (PairFibre C f).card + b * mult C 0) +
      (2 * mult C f - (b + 1))^2 ≤ (b + 1)^2 := by
  linarith [slice_bound C f h b wide, equal_bound C f, count_bound C f ne]

open scoped Classical in
theorem span_below_of_pairs (b : ℤ) (wide : ∀ x : C, 2 * (wt x.val : ℤ) ≤ n + b)
    (limit : ∀ f : Form C, f ≠ 0 →
      (b + 1) ^ 2 < 4 * ((n : ℤ) - 2 * (PairFibre C f).card + b * mult C 0)) :
    Submodule.span (ZMod 2) (low C) = ⊤ := by
  apply span_low C
  intro f h
  by_contra ne
  linarith [slice_discriminant C b wide f ne h, limit f ne, sq_nonneg (2 * mult C f - (b+1))]

theorem span_below_of_codim {r : ℕ} (D : Space n) (h : D ≤ C)
    (rank : Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) D + r)
    (sep : DistinctSums C) (b : ℤ) (wide : ∀ x : D, 2 * (wt x.val : ℤ) ≤ n + b)
    (strict : (b + 1) ^ 2 < 4 * ((n : ℤ) - 2 * 2 ^ r + b * mult D 0)) :
    Submodule.span (ZMod 2) (low D) = ⊤ := by
  apply span_below_of_pairs D b wide
  intro f _
  have z : ((PairFibre D f).card : ℤ) ≤ 2^r := by
    exact_mod_cast project_bound C D h rank sep f
  linarith

end
end LeanPool.ShortBinaryCodes.General.LowDual
