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

public import LeanPool.ShortBinaryCodes.Sieve32Bound
public import LeanPool.ShortBinaryCodes.Tail32Count

/-! The exact outermost layer of every binary [32,10] code with a missed position. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

open Mass32 Bisect32

open scoped Classical in
theorem tail (C : Space 32) (h : Family C) : Tail C := by
  intro i m y high
  let z := clear i (y+ones) + ones
  have hi : z i = 1 := by simp [z,ones]
  have eq : z + ones = clear i (y+ones) := by simp [z,add_assoc,Class32.cancelFun]
  have mask : puncture i z = puncture i y := by
    have p := congrArg (puncture i) eq
    rw [map_add,puncture_clear,map_add] at p
    exact add_right_cancel p
  have far : ∀ u : C.map (clear i), 11 ≤ wt (u.val + z) := by
    rintro ⟨_,x,hx,rfl⟩
    have t := high ⟨x,hx⟩
    change 11 ≤ wt (x + y) at t
    change 11 ≤ wt (clear i x + z)
    rw [wt_puncture i, Pi.add_apply,clear_self,zero_add,hi,ite_eq_right one_ne_zero,
      map_add,puncture_clear,mask]
    rw [wt_puncture i,map_add] at t
    split at t <;> omega
  have a := allowed_clear C h.1 h.2.1 i m
  have k := (rank_clear C h.1 i).trans h.2.1
  obtain ⟨⟨_,x,hx,rfl⟩,g⟩ := threshold _ a k i (zero_clear C i) z hi far
  refine ⟨⟨x,hx⟩,?_⟩
  change wt (clear i x + z + ones) ≤ 1 at g
  change wt (clear i (x + y + ones)) ≤ 1
  rwa [add_assoc,eq,← map_add,← add_assoc] at g

open scoped Classical in
theorem outer (C : Space 32) (h : Family C) :
    (∀ y, distance C y ≤ distance C ones) ∧
    distance C ones = (if ZeroCol C then 12 else 11) ∧
    (∀ y, distance C y = distance C ones ↔ y + ones ∈ C ∨
      (¬ZeroCol C ∧ ∃ i : Fin 32, uncovered C i ∧ y + ones + unit i ∈ C)) ∧
    Nat.card {y : W // distance C y = distance C ones} =
      (if ZeroCol C then 1 else if Repeated C then 3 else 2) * 1024 :=
  ⟨(radius C h).1,(radius C h).2,farthest_iff C h (tail C h),farthest_card C h (tail C h)⟩

end
end LeanPool.ShortBinaryCodes.General.Sieve32
