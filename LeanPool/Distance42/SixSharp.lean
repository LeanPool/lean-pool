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

public import LeanPool.Distance42.FlatMoments
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Pi

/-! A six-dimensional extension with a word of weight 32. Deleting
the last generator row gives the columns of FourExample up to ordering.
The extra coset has eight words of weight 24 and 24 of weight 20. -/

@[expose] public section
namespace FlatGap
open FlatMoments
namespace SixExample
/-- The 6-bit message space used for this example. -/
abbrev M := Fin 6 → ZMod 2

/-- The 42 columns of the dimension-6 example attaining four words of weight 28. -/
def columns : Fin 42 → M :=
  ![![1,1,0,0,0,0], ![1,1,1,0,0,0], ![1,1,0,1,0,0],
    ![1,0,1,1,0,0], ![0,1,1,1,0,0], ![1,1,1,1,0,0],
    ![1,1,0,0,1,0], ![1,0,1,0,1,0], ![0,1,1,0,1,0],
    ![1,1,1,0,1,0], ![1,0,0,1,1,0], ![0,1,0,1,1,0],
    ![1,1,0,1,1,0], ![0,0,1,1,1,0], ![1,0,1,1,1,0],
    ![1,0,1,1,1,0], ![1,1,1,1,1,0], ![1,1,1,1,1,0],
    ![1,0,1,0,0,1], ![1,1,1,0,0,1], ![1,0,0,1,0,1],
    ![1,1,0,1,0,1], ![1,0,1,1,0,1], ![0,1,1,1,0,1],
    ![1,1,1,1,0,1], ![1,1,1,1,0,1], ![1,0,0,0,1,1],
    ![1,1,0,0,1,1], ![1,0,1,0,1,1], ![0,1,1,0,1,1],
    ![1,1,1,0,1,1], ![1,1,1,0,1,1], ![1,0,0,1,1,1],
    ![0,1,0,1,1,1], ![1,1,0,1,1,1], ![1,1,0,1,1,1],
    ![0,0,1,1,1,1], ![1,0,1,1,1,1], ![0,1,1,1,1,1],
    ![0,1,1,1,1,1], ![1,1,1,1,1,1], ![1,1,1,1,1,1]]

/-- The binary linear functional determined by one column. -/
def entry (a : M) : M →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3 + x 4 * a 4 + x 5 * a 5
  map_add' x y := by
    simp only [Pi.add_apply, add_mul]
    ac_rfl
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc]

/-- The coordinate forms obtained by evaluating the displayed columns. -/
def code (j : Fin 42) := entry (columns j)

theorem distance : ∀ x : M, x ≠ 0 → 20 ≤ weight code x := by decide +kernel

theorem heavy : weight code ![1,0,0,0,0,0] = 32 := by decide +kernel

theorem four : count code 28 = 4 := by decide +kernel

end SixExample

theorem four_attained_six :
    ∃ i : Fin 42 → ((Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ (∃ u, weight i u = 32) ∧ count i 28 = 4 :=
  ⟨SixExample.code, SixExample.distance, ⟨_, SixExample.heavy⟩, SixExample.four⟩

end FlatGap
