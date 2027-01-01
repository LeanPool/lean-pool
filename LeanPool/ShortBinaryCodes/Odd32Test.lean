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

public import LeanPool.ShortBinaryCodes.Odd32Frame
import all LeanPool.ShortBinaryCodes.Aut32Moves

/-! Small checkers for the supplement, rotation, translation and four-coordinate identities. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Odd32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

/-- Coordinate permutation toggling the lowest bit of each label. -/
def translate : P where
  toFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30]
  invFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

namespace Tables
variable {f : Tables} {D : Space 32}

open scoped Classical in
/-- Binary combination of five packed vectors selected by the five bits of i. -/
def five (i : I) (p q r s t : ℕ) :=
  (if i.val.testBit 0 then p else 0) ^^^
  (if i.val.testBit 1 then q else 0) ^^^
  (if i.val.testBit 2 then r else 0) ^^^
  (if i.val.testBit 3 then s else 0) ^^^
  (if i.val.testBit 4 then t else 0)

open scoped Classical in
theorem in_table {z : ℕ}
    (gen : ∀ i : I, load z i = five i (load z 1) (load z 2) (load z 4) (load z 8) (load z 16))
    (p : digits (load z 1) ∈ D) (q : digits (load z 2) ∈ D)
    (r : digits (load z 4) ∈ D) (s : digits (load z 8) ∈ D)
    (t : digits (load z 16) ∈ D) (i : I) : digits (load z i) ∈ D := by
  have part (x n : ℕ) (hx : digits x ∈ D) :
      digits (if i.val.testBit n then x else 0) ∈ D := by
    split
    · exact hx
    · rw [show digits 0 = 0 from funext (by decide +kernel)]
      exact D.zero_mem
  rw [gen i]
  simp only [five,xor_add]
  exact D.add_mem (D.add_mem (D.add_mem (D.add_mem (part _ _ p) (part _ _ q))
    (part _ _ r)) (part _ _ s)) (part _ _ t)

open scoped Classical in
theorem in_code (d0 : ones ∈ D) (l : ∀ i, digits (load f.L i) ∈ D)
    (q : ∀ i, digits (load f.Q i) ∈ D) (k : ℕ) : digits (f.code k) ∈ D := by
  rw [code,xor_add,xor_add]
  refine D.add_mem (D.add_mem ?_ (l _)) (q _)
  split
  · rw [show digits 0 = 0 from funext (by decide +kernel)]
    exact D.zero_mem
  · rw [show digits 4294967295 = ones from funext (by decide +kernel)]
    exact d0

/-- Number of rotation steps stored for the given index. -/
def len (r : ℕ) (i : I) := load r i

theorem visit {a n : ℕ} (h : ∀ i : I, (step a)^[len n i] i = idx (min 1 i.val)) :
    ∀ i : I, ∃ m : ℕ, ∃ j : Fin 2, (step a)^[m] i = idx j.val :=
  fun i => ⟨len n i,⟨min 1 i.val,by omega⟩,h i⟩

/-- The packed decompositions agree with the translated words at every coordinate. -/
abbrev checksShift (f : Tables) (z ans : ℕ) :=
  ∀ i j : I, (load z i).testBit (translate j).val = (f.unpack (load ans i)).testBit j.val

theorem shift_part (h : f.Data D) {z ans : ℕ} (ok : f.checksShift z ans) (i : I) :
    f.frame D (pull translate (digits (load z i))) := by
  have he : pull translate (digits (load z i)) = digits (f.unpack (load ans i)) := by
    funext j
    change digits _ (translate j) = _
    simp only [digits,ok]
  rw [he]
  exact unpack_mem h _

/-- Check the four-term identities obtained by toggling the lowest coordinate bit. -/
abbrev tetrads (f : Tables) (quad : ℕ) :=
  ∀ j : I, (1 <<< j.val) ^^^ (2 ^^^ 1) ^^^ (1 <<< (join j 1).val) =
    f.unpack (load quad j)

theorem tetrads_mem (h : f.Data D) {quad : ℕ} (hquad : f.tetrads quad) :
    ∀ j : I, ∃ k : I, f.frame D (unit j + (unit 1 + unit 0) + unit k) := by
  intro j
  refine ⟨join j 1,?_⟩
  have hm := unpack_mem h (load quad j)
  rw [← hquad j,xor_add,xor_add,xor_add] at hm
  exact hm

open scoped Classical in
theorem certificate (h : f.Data D) (hd : D = D3 ∨ D = D5) (m : f.Motion)
    {qa qb qc quad : ℕ} (sa : f.checksShift f.A qa)
    (sb : f.checksShift f.B qb) (sc : f.checksShift f.C qc)
    (hquad : f.tetrads quad) {w : Fin 2 → I → ℕ} (hw : f.checks w) :
    OddBound D := by
  have ir : R ∈ isometries D := by
    rcases hd with rfl|rfl
    · exact stable3
    · exact stable5
  have it : translate ∈ isometries D := by
    have et : translate = Group32.T := by
      apply Equiv.ext
      decide +kernel
    rw [et]
    exact Group32.shift D hd
  have ht : Stable (f.frame D) translate := by
    apply stable_by h it
    rintro z (rfl|rfl|rfl)
    · exact shift_part h sa
    · exact shift_part h sb
    · exact shift_part h sc
  exact odd_of_frame (contains_D h D.zero_mem) (frame_add h) (rotation_stable ir m)
    ht rfl ir it (tetrads_mem h hquad) (reduced h ir m hw)

end Tables

end
end LeanPool.ShortBinaryCodes.General.Odd32
