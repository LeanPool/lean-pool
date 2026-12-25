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

public import LeanPool.ShortBinaryCodes.Universal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second moment on a coset of a binary subcode is at most its
value on the subcode. The coordinates need not be distinct. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Base31
open Finset
noncomputable section
variable {n : ℕ}
/-- Binary words of length n. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

open scoped Classical in
/-- The integer sign character of the binary field. -/
def chi (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

private theorem chi_add : ∀ u v : ZMod 2, chi (u + v) = chi u * chi v := by decide

open scoped Classical in
private theorem chi_orthogonal {G : Type*} [AddCommGroup G] [Fintype G] (f : G →+ ZMod 2) :
    ∑ x, chi (f x) = if ∀ x, f x = 0 then (Fintype.card G : ℤ) else 0 :=
  orthogonal f

open scoped Classical in
/-- The sum of the coordinate signs over the selected positions. -/
def amp (S : Finset (Fin n)) (x : Bits n) : ℤ := ∑ i ∈ S, chi (x i)

open scoped Classical in
/-- Restriction of a codeword to the selected positions. -/
def obs (C : Space n) (S : Finset (Fin n)) : C →ₗ[ZMod 2] (S → ZMod 2) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
/-- The subspace of codewords vanishing at every selected position. -/
def avoid (C : Space n) (S : Finset (Fin n)) : Submodule (ZMod 2) C := (obs C S).ker

open scoped Classical in
theorem mem_avoid {C : Space n} {S : Finset (Fin n)} {x : C} :
    x ∈ avoid C S ↔ ∀ i ∈ S, x.val i = 0 := by
  change obs C S x = 0 ↔ _
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i i.property⟩

open scoped Classical in
theorem avoid_rank (C : Space n) (S : Finset (Fin n)) :
    Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) (avoid C S) + S.card := by
  have a := (obs C S).finrank_range_add_finrank_ker
  have b := (obs C S).range.finrank_le
  rw [Module.finrank_pi,Fintype.card_coe] at b
  unfold avoid
  omega

variable {C : Space n} (H : Submodule (ZMod 2) C) (S : Finset (Fin n))

/-- Sum of two coordinate functionals on the specified subspace. -/
def pair (i j : Fin n) : H →+ ZMod 2 where
  toFun x := x.val.val i + x.val.val j
  map_zero' := zero_add _
  map_add' _ _ := add_add_add_comm _ _ _ _

open scoped Classical in
/-- Count ordered pairs of selected coordinates agreeing throughout the subspace. -/
def coincidences : ℤ :=
  ∑ i ∈ S, ∑ j ∈ S, if ∀ x : H, pair H i j x = 0 then (1 : ℤ) else 0

open scoped Classical in
theorem enough_coincidences : (S.card : ℤ) ≤ coincidences H S := by
  have eq (x : ZMod 2) : x+x = 0 := by revert x; decide
  calc
    (S.card : ℤ) = ∑ _i ∈ S, (1:ℤ) := by simp
    _ ≤ coincidences H S := by
      apply sum_le_sum
      intro i hi
      have a : ∀ x : H, pair H i i x = 0 := fun x => eq _
      refine le_trans ?_ (single_le_sum (f := fun j =>
        if ∀ x : H, pair H i j x = 0 then (1 : ℤ) else 0)
        (fun j _ => by split <;> decide) hi)
      simp [a]

variable [fH : Fintype H]

open scoped Classical in
private theorem moment (v : Bits n) :
    (∑ x : H, amp S (x.val.val + v) ^ 2) =
    ∑ i ∈ S, ∑ j ∈ S,
      (if ∀ x : H, pair H i j x = 0 then (Fintype.card H : ℤ) else 0) *
        chi (v i + v j) := by
  have row (x : H) : amp S (x.val.val + v) ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, chi (pair H i j x) * chi (v i + v j) := by
    unfold amp
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    change chi (x.val.val i + v i) * chi (x.val.val j + v j) =
      chi (x.val.val i + x.val.val j) * _
    simp only [chi_add]
    ring
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  have ho := @chi_orthogonal (↥H) _ fH (pair H i j)
  rw [ho]

open scoped Classical in
theorem moment_zero :
    (∑ x : H, amp S x.val.val ^ 2) = Fintype.card H * coincidences H S := by
  have t := moment H S 0
  simp only [add_zero, Pi.zero_apply, show chi 0 = 1 from rfl, mul_one] at t
  rw [t]
  unfold coincidences
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> simp

open scoped Classical in
theorem coset_le (v : Bits n) :
    ∑ x : H, amp S (x.val.val + v) ^ 2 ≤ ∑ x : H, amp S x.val.val ^ 2 := by
  rw [moment H S v,moment_zero]
  unfold coincidences
  simp only [mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  unfold chi
  split_ifs <;> simp

end
end LeanPool.ShortBinaryCodes.General.Base31
