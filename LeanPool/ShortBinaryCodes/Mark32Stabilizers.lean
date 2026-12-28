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

public import LeanPool.ShortBinaryCodes.Mark32Normal

/-! Sizes of the stabilizers of a column and the two special conditions
on it. Only the repeated case admits two choices of the marked position. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Mark32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

open scoped Classical in
/-- Number of parameter pairs stabilizing the chosen column. -/
def stabilizerSize (i : Tag) : ℕ := if i = 0 then 155 else if i.val < 4 then 5 else 1

open scoped Classical in
theorem stabilizer_size (e : Bool) (i : Tag) :
    Nat.card {k : K // sample i = act e k (sample i)} = stabilizerSize i := by
  let P (k : K) := (i = 0 ∨ k.1 = 0) ∧ (i.val < 4 ∨ k.2 = 0)
  have eq : (fun k => sample i = act e k (sample i)) = P := by
    funext k
    apply propext
    rw [normal_unique,and_iff_right rfl]
  change Nat.card (Subtype (fun k => sample i = act e k (sample i))) = _
  rw [eq]
  by_cases h : i = 0
  · subst i
    let b : K ≃ Subtype P := {
      toFun := fun k => ⟨k, .inl rfl, .inl (by decide)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [← Nat.card_congr b,Nat.card_prod,Nat.card_fin,Nat.card_fin]
    rfl
  by_cases g : i.val < 4
  · let b : J ≃ Subtype P := {
      toFun := fun j => ⟨(0,j), .inr rfl, .inl g⟩
      invFun := fun k => k.val.2
      left_inv := fun _ => rfl
      right_inv := fun k => Subtype.ext (Prod.ext (k.property.1.resolve_left h).symm rfl) }
    rw [← Nat.card_congr b,Nat.card_fin]
    simp [stabilizerSize,h,g]
  · let b : Unit ≃ Subtype P := {
      toFun := fun _ => ⟨(0,0), .inr rfl, .inr rfl⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun k => Subtype.ext (Prod.ext (k.property.1.resolve_left h).symm
        (k.property.2.resolve_left g).symm) }
    rw [← Nat.card_congr b]
    simp [stabilizerSize,h,g]

open scoped Classical in
theorem repeats (e : Bool) (i : Tag) :
    (∃ j : Fin 32, j ≠ 0 ∧ enc (sample i) = column (rows e) j) ↔ i = 3 := by
  revert e i
  decide +kernel

theorem zero_mark (i : Tag) : enc (sample i) = 0 ↔ i = 0 := by
  revert i
  decide +kernel

open scoped Classical in
/-- Automorphism order after the extra symmetry for a repeated column is included. -/
def size (i : Tag) : ℕ := stabilizerSize i * (if i = 3 then 2 else 1)

theorem size_formula (i : Tag) :
    size i = ![155,5,5,10,1,1,1,1,1,1] i := by
  revert i
  decide +kernel

end
end LeanPool.ShortBinaryCodes.General.Mark32
