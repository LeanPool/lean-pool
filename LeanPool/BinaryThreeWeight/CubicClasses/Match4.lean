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

public import LeanPool.BinaryThreeWeight.CubicClasses.ChartMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Explicit map 4. All binary inputs checked by reduction in the kernel. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

/-- Linear part of the affine witness for template 4. -/
def map4 (z : Chart) : V :=
  ![z.2.1 + z.2.2.1, z.1.1.2.2, z.1.2.1, z.1.1.1 + z.1.1.2.1, z.1.1.2.1,
    z.1.2.2.2, z.2.2.2, z.2.1, z.1.2.1 + z.1.2.2.1]

theorem identified4 : identified (.inr 1) := by
  refine identify _ 5 ![1,1,1,1,1,1,0,1,1] (by unfold topFour; decide) map4 ?_ ?_ ?_
  · intro x y
    funext t
    fin_cases t <;> simp [map4]
    all_goals ring
  · decide +kernel
  · simp only [entry,middle,lastSlice,diag,ref,← punct_eq]
    decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Four
