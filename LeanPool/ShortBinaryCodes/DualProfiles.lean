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

public import LeanPool.ShortBinaryCodes.DualMacWilliams
import Mathlib.Data.List.GetD

/-! Explicit binary MacWilliams transforms for the two primal spectra.
All evaluation below is by reduction checked by the Lean kernel. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.BinaryDual
open Finset
noncomputable section

/-- Entries in order of increasing dual weight, starting at zero. -/
def profile31 : List ℕ :=
  [1,0,0,0,0,186,806,2635,7905,18910,41602,85560,142600,195300,251100,301971,
   301971,251100,195300,142600,85560,41602,18910,7905,2635,806,186,0,0,0,0,1]

/-- Entries in order of increasing dual weight, starting at zero. -/
def profile32 : List ℕ :=
  [1,0,0,0,0,0,992,0,10540,0,60512,0,228160,0,446400,0,603942,
   0,446400,0,228160,0,60512,0,10540,0,992,0,0,0,0,0,1]

/-- Fast, provably equivalent evaluation avoids the branching recursion of choose. -/
private def binom (a b : ℕ) : ℕ := a.descFactorial b / b.factorial

/-- Sum the first terms in the signed binomial expression for a Krawtchouk coefficient. -/
private def partialRow (n w k : ℕ) : ℕ → ℤ
  | 0 => 0
  | r+1 => partialRow n w k r + (binom w r : ℤ) * (binom (n-w) (k-r) : ℤ) * (-1)^r

private theorem eval_row (n w k : ℕ) :
    kraw n w k = partialRow n w k (k+1) := by
  unfold kraw
  generalize k+1 = m
  induction m with
  | zero => rw [sum_range_zero,partialRow]
  | succ m ih =>
    rw [sum_range_succ,ih,partialRow]
    simp only [binom,Nat.choose_eq_descFactorial_div_factorial]

theorem transform31 (k : ℕ) (hk : k ≤ 31) :
    kraw 31 0 k + 310 * kraw 31 12 k + 527 * kraw 31 16 k + 186 * kraw 31 20 k =
      1024 * (profile31.getD k 0 : ℤ) := by
  have fixed : ∀ j : Fin 32,
      partialRow 31 0 j.val (j.val+1) + 310 * partialRow 31 12 j.val (j.val+1) +
      527 * partialRow 31 16 j.val (j.val+1) + 186 * partialRow 31 20 j.val (j.val+1) =
      1024 * (profile31.getD j.val 0 : ℤ) := by decide +kernel
  simp only [eval_row]
  exact fixed ⟨k,Nat.lt_succ_of_le hk⟩

theorem transform32 (k : ℕ) (hk : k ≤ 32) :
    kraw 32 0 k + 496 * kraw 32 12 k + 1054 * kraw 32 16 k + 496 * kraw 32 20 k +
      kraw 32 32 k = 2048 * (profile32.getD k 0 : ℤ) := by
  have fixed : ∀ j : Fin 33,
      partialRow 32 0 j.val (j.val+1) + 496 * partialRow 32 12 j.val (j.val+1) +
      1054 * partialRow 32 16 j.val (j.val+1) + 496 * partialRow 32 20 j.val (j.val+1) +
      partialRow 32 32 j.val (j.val+1) = 2048 * (profile32.getD j.val 0 : ℤ) := by decide +kernel
  simp only [eval_row]
  exact fixed ⟨k,Nat.lt_succ_of_le hk⟩

end
end LeanPool.ShortBinaryCodes.General.BinaryDual
