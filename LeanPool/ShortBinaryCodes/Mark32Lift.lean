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

public import LeanPool.ShortBinaryCodes.Mark32Bits
import all LeanPool.ShortBinaryCodes.Orbit32Action3
import all LeanPool.ShortBinaryCodes.Orbit32Action5

/-! The two generators transport every column. Transport is worded for all
1024 possible extra columns, not just the columns already in the code. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Mark32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

/-- The linear transformation of both five-bit blocks induced by squaring. -/
private def square : Point →ₗ[B] Point where
  toFun x :=
    ![x 0 + x 4, x 3, x 1 + x 4, x 3 + x 4, x 2,
      x 5 + x 9, x 8, x 6 + x 9, x 8 + x 9, x 7]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ac_rfl
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [smul_eq_mul, mul_add]

/-- A linear map realizes the coordinate permutation and acts on both blocks as prescribed. -/
def Lift (e : Bool) (p q : P) : Prop :=
  ∃ L : Point →ₗ[B] Point, (∀ j, column (rows e) (p j) = L (column (rows e) j)) ∧
    ∀ x y, L (enc (x,y)) = enc (p x, q y)

private theorem split_enc (x y : I) : enc (x,y) = enc (x,0) + enc (0,y) := by
  funext i
  have z : ∀ i : ℕ, readBit 0 i = 0 := by
    intro n
    change ((0 >>> n % 2 : ℕ) : B) = 0
    simp
  fin_cases i <;> simp [enc,z]

private theorem by_blocks (p q : P) (L : Point →ₗ[B] Point)
    (lo : ∀ x, L (enc (x, 0)) = enc (p x, 0))
    (hi : ∀ y, L (enc (0, y)) = enc (0, q y)) :
    ∀ x y, L (enc (x,y)) = enc (p x, q y) := by
  intro x y
  rw [split_enc x y,map_add,lo,hi,← split_enc]

theorem lift_square (e : Bool) : Lift e F F := by
  refine ⟨square, ?_, ?_⟩
  · cases e <;> decide +kernel
  · exact by_blocks F F square (by decide +kernel) (by decide +kernel)

theorem lift_rotate (e : Bool) : Lift e R (rot e) := by
  cases e
  · exact ⟨rotate3, by decide +kernel,
      by_blocks _ _ rotate3 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨rotate5, by decide +kernel,
      by_blocks _ _ rotate5 (by decide +kernel) (by decide +kernel)⟩

theorem Lift.mul {e : Bool} {p q r s : P} (u : Lift e p q) (v : Lift e r s) :
    Lift e (p*r) (q*s) := by
  obtain ⟨L, h, f⟩ := u
  obtain ⟨M, k, g⟩ := v
  refine ⟨L.comp M, fun j => ?_, fun x y => ?_⟩
  · rw [LinearMap.comp_apply, Equiv.Perm.mul_apply,h,k]
  · rw [LinearMap.comp_apply,g,f]; rfl

theorem Lift.pow {e : Bool} {p q : P} (u : Lift e p q) (n : ℕ) :
    Lift e (p^n) (q^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ⟨LinearMap.id, fun _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul u

/-- Permutation of the upper block in the chosen row model. -/
def highMove (e : Bool) (k : K) : P := rot e ^ k.1.val * F ^ k.2.val

theorem lift_move (e : Bool) (k : K) : Lift e (move k) (highMove e k) :=
  ((lift_rotate e).pow k.1.val).mul ((lift_square e).pow k.2.val)

/-- Action of a base automorphism on the two blocks of an inserted column. -/
def act (e : Bool) (k : K) (u : Pair) : Pair := (move k u.1,highMove e k u.2)

end
end LeanPool.ShortBinaryCodes.General.Mark32
