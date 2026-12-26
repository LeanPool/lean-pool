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

public import LeanPool.BinaryThreeWeight.CubicClasses.Match0
public import LeanPool.BinaryThreeWeight.CubicClasses.Match1
public import LeanPool.BinaryThreeWeight.CubicClasses.Match2
public import LeanPool.BinaryThreeWeight.CubicClasses.Match3
public import LeanPool.BinaryThreeWeight.CubicClasses.Match4
public import LeanPool.BinaryThreeWeight.CubicClasses.Match5
import Mathlib.Tactic.FinCases

/-! Finite certification of all six maps with the inverse orientation. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

theorem all_identified (n : Template) : identified n := by
  rcases n with i|i
  · fin_cases i
    · exact identified0
    · exact identified1
    · exact identified2
  · fin_cases i
    · exact identified3
    · exact identified4
    · exact identified5

/-- The given sign has an affine representative with index 0, 1, 4 or 5. -/
def FourCovered (g : V → ℤ) : Prop :=
  ∃ (i : Fin 8) (e : Unrestricted.Change) (a : V), i ∈ catalog ∧
    ∀ x, g (e (x+a)) = representative i x

theorem four_of_chart {g : V → ℤ} {n : Template}
    (L : Chart ≃ₗ[B] V) (a : V) (eq : ∀ z, g (L z + a) = entry n z) :
    FourCovered g :=
  from_chart (all_identified n) L a eq

theorem covered_of_four {g : V → ℤ} (h : FourCovered g) : Covered g := by
  obtain ⟨i,e,a,_,p⟩ := h
  exact ⟨i,e,a,p⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Four
