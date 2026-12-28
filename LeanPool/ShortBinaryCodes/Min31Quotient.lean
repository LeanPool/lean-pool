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

public import LeanPool.ShortBinaryCodes.Min31Subgroup
import all LeanPool.ShortBinaryCodes.Min31Moments
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An integral tangent inequality for light-word spans. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
open Finset
noncomputable section

variable {n : ℕ} (C D : Space n)

open scoped Classical in
/-- Codimension obstruction for the span of words strictly below half length.
It only requires an upper weight bound on the parent and a squared deviation
bound on the nonzero words of the subcode containing these light words.
The parameter j can be chosen after the codimension is known. -/
theorem quotient_moment (h : D ≤ C) (contains : ∀ x ∈ C, 2 * wt x < n → x ∈ D)
    (a b j : ℤ) (hb : 0 ≤ b) (hj : 0 < j)
    (wide : ∀ x : C, 2 * (wt x.val : ℤ) ≤ n + b)
    (bound : ∀ x : D, x ≠ 0 → ((n:ℤ) - 2 * wt x.val) ^ 2 ≤ a)
    (large : b ≤ 2 * j * 2 ^ (Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) D)) :
    (2:ℤ)^Module.finrank (ZMod 2) C * (2*(n+b*mult C 0)-b*(j+1)) ≤
      2*(2^Module.finrank (ZMod 2) D * a + n^2 - a) := by
  let t : ℤ := 2^(Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) D)
  have fac : (2:ℤ)^Module.finrank (ZMod 2) C =
      t*2^Module.finrank (ZMod 2) D := by
    unfold t
    rw [← pow_add, Nat.sub_add_cancel (Submodule.finrank_mono h)]
  have z : (n:ℤ) ≤ orderedCount C 0 := by
    linarith only [restriction_collision C D h 0 0]
  have e := mul_le_mul_of_nonneg_left (restriction_collision C D h 0 j) hb
  have extra := mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr z)
  have step : t*(2*(n+b*mult C 0)-b*(j+1)) ≤
      2*(t*(orderedCount C 0 + b*mult C 0) - b*mult D 0) := by
    apply le_of_mul_le_mul_left _ hj
    unfold t
    linarith only [e, extra]
  have first := subgroup_moment C D h contains a b wide bound
  rw [fac] at first ⊢
  have k := mul_le_mul_of_nonneg_left step
    (show (0:ℤ) ≤ 2^Module.finrank (ZMod 2) D from pow_nonneg (by decide) _)
  linarith only [first,k]

end
end LeanPool.ShortBinaryCodes.General.LowDual
