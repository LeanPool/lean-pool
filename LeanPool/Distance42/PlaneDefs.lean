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

public import LeanPool.Distance42.FlatOrth
public import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

/-! A common full-support eight-dimensional realization of both plane counts.
A plane is a fiber of a surjective linear map from eight to six bits.
Every fiber has four geometric points. Count column positions with multiplicity.
Each fiber of column mass two, together with the chosen fiber of column mass six,
determines one affine three-flat of column mass eight. -/

@[expose] public section
namespace FlatPlane
open Finset FlatOrth

/-- Eight binary coordinates for a column or a message. -/
abbrev W := Fin 8 → ZMod 2
/-- The six-bit quotient space. -/
abbrev Q := Fin 6 → ZMod 2

/-- The binary linear functional given by the dot product with the specified column. -/
def eval8 (a : W) : W →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3 +
             x 4 * a 4 + x 5 * a 5 + x 6 * a 6 + x 7 * a 7
  map_add' x y := by
    simp only [Pi.add_apply, add_mul]
    ac_rfl
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

/-- Number of positions bearing the given quotient label, counting repetitions. -/
def mass (q : Fin 48 → Q) (y : Q) : ℕ := (univ.filter fun j => q j = y).card

/-- Some linear surjection to six bits has a fibre of mass six and exactly t fibres of mass two. -/
def HasPlane (c : Fin 48 → W) (t : ℕ) : Prop :=
  ∃ p : W →ₗ[ZMod 2] Q, Function.Surjective p ∧
    ∃ y : Q, mass (p ∘ c) y = 6 ∧ (univ.filter fun z => mass (p ∘ c) z = 2).card = t

end FlatPlane
