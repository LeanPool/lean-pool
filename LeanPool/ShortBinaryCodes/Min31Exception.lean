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

public import LeanPool.ShortBinaryCodes.Min31Quotient
import all LeanPool.ShortBinaryCodes.Min31Moments
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The only possible exception to a codimension-one bound at length 32. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
open Finset
noncomputable section

private theorem card_mono (r s : ℕ) (h : r ≤ s) : (2:ℤ)^r ≤ 2^s :=
  pow_le_pow_right₀ (by decide) h

open scoped Classical in
/-- For binary length 32 with all nonzero weights between 12 and 20,
losing two dimensions upon generating by the light words is possible
in dimension at least six only at dimension six, with full support. -/
theorem two_loss_32 (C D : Space 32) (h : D ≤ C)
    (contains : ∀ x ∈ C, 2 * wt x < 32 → x ∈ D)
    (window : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val ∧ wt x.val ≤ 20)
    (rank : 6 ≤ Module.finrank (ZMod 2) C)
    (gap : Module.finrank (ZMod 2) D + 2 ≤ Module.finrank (ZMod 2) C) :
    Module.finrank (ZMod 2) C = 6 ∧ Module.finrank (ZMod 2) D = 4 ∧ mult C 0 = 0 := by
  let k := Module.finrank (ZMod 2) C
  let r := Module.finrank (ZMod 2) D
  change 6 ≤ k at rank
  change r + 2 ≤ k at gap
  have wide (x : C) : 2 * (wt x.val : ℤ) ≤ (32:ℤ) + (8:ℤ) := by
    by_cases hx : x = 0
    · subst x; norm_num [wt]
    have := (window x hx).2
    omega
  have bound (x : D) (hx : x ≠ 0) : ((32:ℤ) - 2 * (wt x.val : ℤ))^2 ≤ 64 := by
    let i := Submodule.inclusion h
    have ne : i x ≠ 0 := fun hh =>
      hx (Submodule.inclusion_injective h (hh.trans (map_zero i).symm))
    have a : 12 ≤ wt x.val ∧ wt x.val ≤ 20 := window (i x) ne
    nlinarith only [Int.mul_nonneg
      (show (0:ℤ) ≤ (wt x.val:ℤ) - 12 by omega)
      (show (0:ℤ) ≤ 20 - (wt x.val:ℤ) by omega)]
  have large : (8:ℤ) ≤ 2*1*2^(k-r) := by
    linarith only [card_mono 2 (k-r) (by omega)]
  have b := quotient_moment C D h contains 64 8 1 (by decide) (by decide) wide bound large
  change (2:ℤ)^k * (2*((32:ℤ)+8*mult C 0)-8*(1+1)) ≤
    2*(2^r*64+(32:ℤ)^2-64) at b
  have s : 64 ≤ (2:ℤ)^k := by linarith only [card_mono 6 k rank]
  have d : (2:ℤ)^r*4 ≤ 2^k := by
    have e := card_mono (r+2) k gap
    rw [pow_add] at e
    exact e
  have z : (0:ℤ) ≤ mult C 0 := by unfold mult; omega
  have nn := mul_nonneg (show 0 ≤ (2:ℤ)^k by omega) z
  have ks : k = 6 := by
    by_contra bad
    linarith only [b, d, nn, card_mono 7 k (by omega)]
  change k = 6 ∧ r = 4 ∧ _
  refine ⟨ks, ?_, ?_⟩
  · by_contra bad
    have stronger := card_mono (r+3) k (by omega)
    rw [pow_add] at stronger
    linarith only [b, nn, s, stronger]
  · by_contra bad
    have more := mul_le_mul_of_nonneg_left
      (show (1:ℤ) ≤ mult C 0 by omega) (show 0 ≤ (2:ℤ)^k by omega)
    linarith only [b, d, s, more]

end
end LeanPool.ShortBinaryCodes.General.LowDual
