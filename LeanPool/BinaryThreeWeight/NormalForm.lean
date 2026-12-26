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

public import LeanPool.BinaryThreeWeight.Layers
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.Ring

/-! An alternative short certificate for the Walsh filtering step. The
coverage of the eight inputs and the exclusion of a lift of the last one
are separate problems. This module proves the implication in between. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

open scoped Classical in
/-- The nine least significant bits of a natural number as a binary vector. -/
def bits (n : ℕ) : V := fun i => if n.testBit i.val then 1 else 0

/-- The natural number encoding a vector with coordinate zero least significant. -/
def number (x : V) : ℕ :=
  (x 0).val + 2*(x 1).val + 4*(x 2).val + 8*(x 3).val + 16*(x 4).val +
  32*(x 5).val + 64*(x 6).val + 128*(x 7).val + 256*(x 8).val

theorem bits_number : ∀ n : Fin 512, number (bits n.val) = n.val := by decide +kernel

open scoped Classical in
private noncomputable def enumV : Fin 512 ≃ V :=
  Equiv.ofBijective (fun i => bits i.val) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_fin,card]⟩
    intro i j h
    apply Fin.ext
    exact (bits_number i).symm.trans ((congrArg number h).trans (bits_number j)))

/-- ANF masks, including 0 for a constant monomial. -/
def polynomials : Fin 8 → List ℕ :=
  ![[3,5,10,12,17,20,21,34,40,42,48,64,65,66,67,128,132,136,140,256,272,288,304],
    [0,33,37,74,288,290,400], [0,5,37,74,290,400], [0,37,74,144,290,400],
    [0,7,32,33,34,81,137,160,162,256,257,260,264,268,289], [0,13,26,193,273,292],
    [0,13,26,193,257,273,288,292], [0,4,5,13,26,36,193,260,273,292]]

open scoped Classical in
/-- Change sign once for each mask whose bits all occur in `n`. -/
def evaluate (n : ℕ) : List ℕ → ℤ
  | [] => 1
  | m :: ms => if n &&& m = m then -evaluate n ms else evaluate n ms

/-- The sign of the indexed polynomial evaluated at the encoded vector. -/
def representative (i : Fin 8) (x : V) := evaluate (number x) (polynomials i)
/-- The representative with index zero. -/
def model := representative 0

private def accumulate (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => accumulate f n + f n

open scoped Classical in
private theorem accumulate_sum (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range n, f i = accumulate f n := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [sum_range_succ,ih,accumulate]

private def frequency (i : Fin 8) (j : Fin 9) :=
  accumulate (fun n => evaluate n (polynomials i) * bitSign (bits n j)) 512

open scoped Classical in
private theorem compute (i : Fin 8) (j : Fin 9) :
    transform (representative i) (LinearMap.proj j) = frequency i j := by
  unfold transform frequency
  rw [← accumulate_sum,← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv enumV
  intro n
  change evaluate n.val _ * bitSign (bits n.val j) =
    evaluate (number (bits n.val)) _ * bitSign (bits n.val j)
  rw [bits_number]

/-- The coordinate used to exhibit a transform value of `-104` for each nonzero index. -/
def forbidden : Fin 8 → Fin 9 := ![0,5,1,1,0,0,0,0]

open scoped Classical in
theorem model_transform (j : Fin 9) :
    transform model (LinearMap.proj j) = if j.val < 6 then 72 else 40 := by
  rw [model,compute]
  revert j
  decide +kernel

open scoped Classical in
theorem obstruction (i : Fin 8) (ne : i ≠ 0) :
    transform (representative i) (LinearMap.proj (forbidden i)) = -104 := by
  rw [compute]
  revert i
  decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted
