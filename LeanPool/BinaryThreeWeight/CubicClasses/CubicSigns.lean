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

public import LeanPool.BinaryThreeWeight.CubicClasses.CubeParity
public import LeanPool.BinaryThreeWeight.CubicClasses.Invariant
import Mathlib.Tactic.Ring

/-! Any sum of binary monomials of degree at most three gives a cubic sign. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Twist Bias

theorem sign_diff (f : V → B) (u : V) :
    diff (fun x => bitSign (f x)) u = fun x => bitSign (Twist.delta u f x) := by
  funext x
  rw [diff,Twist.delta,sign_mul,mul_comm]

theorem cubic_sign {p : V → B} (h : Van 4 p) (u : V) :
    IsQuad (diff (fun x => bitSign (p x)) u) := by
  rw [sign_diff]
  intro v
  rw [sign_diff]
  let d := Twist.delta v (Twist.delta u p)
  refine ⟨fun x => bitSign (d x+d 0),fun _ => sign_options _,?_,?_⟩
  · intro x y
    rw [← sign_mul]
    have e := h u v y x 0
    change Twist.delta x (Twist.delta y d) 0 = 0 at e
    simp only [Twist.delta,zero_add] at e
    apply congrArg bitSign
    exact (by decide : ∀ a b c d : B, a+b+(c+d)=0 → a+d=b+d+(c+d)) _ _ _ _ e
  · intro x
    change bitSign (d x)=bitSign (d 0)*bitSign (d x+d 0)
    rw [← sign_mul,add_left_comm,twice,add_zero]

/-- Binary monomials of degree at most three on the nine coordinates. -/
inductive Mon where
  /-- The constant monomial one. -/
  | unit
  /-- One coordinate. -/
  | lin (i : Fin 9)
  /-- Product of two coordinates. -/
  | pair (i j : Fin 9)
  /-- Product of three coordinates. -/
  | triple (i j k : Fin 9)

/-- Decode a mask whose set bits name at most three of the nine coordinates. -/
def Mon.ofMask (mask : ℕ) : Option Mon :=
  if mask < 512 then
    match (List.finRange 9).filter (fun coordinate => mask.testBit coordinate.val) with
    | [] => some .unit
    | [i] => some (.lin i)
    | [i, j] => some (.pair i j)
    | [i, j, k] => some (.triple i j k)
    | _ => none
  else
    none

/-- Decode every monomial of a polynomial using the given degree and range check. -/
def decodeMonomials (masks : List ℕ) (valid : (masks.mapM Mon.ofMask).isSome) : List Mon :=
  (masks.mapM Mon.ofMask).get valid

/-- Evaluate the monomial at a binary vector. -/
def Mon.eval : Mon → V → B
  | .unit, _ => 1
  | .lin i, x => x i
  | .pair i j, x => x i*x j
  | .triple i j k, x => x i*x j*x k

/-- Sum a list of monomials over the two-element field. -/
def poly : List Mon → V → B
  | [], _ => 0
  | m::ms, x => m.eval x + poly ms x

theorem higher {f : V → B} {n : ℕ} (h : Van n f) : Van (n+1) f :=
  fun v => vsum (vshift h v) h

theorem lin_two (i : Fin 9) : Van 2 (fun x : V => x i) := by
  intro u v x
  simp only [Twist.delta,Pi.add_apply]
  exact (by decide : ∀ x v u : B, x+v+u+(x+v)+(x+u+x)=0) _ _ _

theorem degree4 (ms : List Mon) : Van 4 (poly ms) := by
  induction ms with
  | nil => exact vzero _
  | cons m ms ih =>
    have hm : Van 4 m.eval := by
      cases m with
      | unit =>
        have c : Van 1 (fun _ : V => (1:B)) := fun _ _ => by change (1:B)+1=0; decide
        exact higher (higher (higher c))
      | lin i => exact higher (higher (lin_two i))
      | pair i j => exact higher (vprod (lin_two i) (lin_two j))
      | triple i j k => exact vprod (vprod (lin_two i) (lin_two j)) (lin_two k)
    exact vsum hm ih

/-- A sign of total −184 whose multiplicative first differences are quadratic. -/
def admissible (g : V → ℤ) : Prop :=
  IsSign g ∧ (∀ u, IsQuad (diff g u)) ∧ ∑ x, g x = -184

theorem good {i : Fin 8} {p : ℕ} (input : Matches p (representative i))
    (mass : coeff p 0 9 0 = -184) (ms : List Mon)
    (check : ∀ t : Fin 512, bitSign (poly ms (readCube 9 t.val)) = signAt p t.val) :
    admissible (representative i) := by
  have eq : representative i = fun x => bitSign (poly ms x) := by
    funext x
    obtain ⟨j,rfl⟩ := listV.surjective x
    exact (input j).symm.trans (check j).symm
  refine ⟨?_,?_,(match_sum input).symm.trans mass⟩
  · rw [eq]
    exact fun _ => sign_options _
  rw [eq]
  exact cubic_sign (degree4 ms)

end LeanPool.BinaryThreeWeight.Unrestricted.Four
