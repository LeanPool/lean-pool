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

public import LeanPool.ShortBinaryCodes.Orbit32Moves
public import LeanPool.ShortBinaryCodes.Orbit32Parent5
import Mathlib.Tactic.FinCases

/-! The five shears for the power-5 graph and the nonzero high orbit.
All column equalities and the orbit certificate are checked by reduction. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32.Orbit32
open LeanPool.ShortBinaryCodes.General.Sep32
noncomputable section

/-- The specified binary masks for the action on the D5 parameters. -/
private def masks5 : Fin 5 → Fin 5 → Fin 5 → B :=
  ![![![0,0,1,0,1],![0,1,0,1,1],![0,0,0,1,0],![0,0,1,0,1],![0,1,0,0,0]],
    ![![0,0,0,0,0],![1,0,0,0,1],![0,0,0,0,1],![0,0,0,1,1],![1,0,1,0,1]],
    ![![1,0,0,0,1],![0,0,0,1,0],![0,0,0,0,1],![1,0,0,1,1],![0,1,0,1,0]],
    ![![0,0,0,0,1],![1,0,1,0,0],![1,0,0,0,1],![0,1,1,0,1],![0,0,1,0,1]],
    ![![1,0,1,1,0],![1,1,0,0,0],![0,1,1,1,0],![1,1,1,1,0],![0,1,0,1,0]]]

/-- The five parameter offsets for the D5 action. -/
private def offsets5 : Fin 5 → Point :=
  ![![1,0,0,0,0,1,0,0,0,0],
    ![0,1,0,0,0,1,0,1,0,0],
    ![0,0,1,0,0,1,0,0,0,1],
    ![0,0,0,1,0,1,1,1,1,1],
    ![0,0,0,0,1,0,0,1,1,0]]

theorem shifts5 : Translations rows5 :=
  translations_of_shears rows5 good5 toggle masks5 offsets5
    (by decide +kernel) (by decide +kernel)

/-- The linear transformation of the ten parameters induced by rotation for D5. -/
private def rotate5 : Point →ₗ[B] Point where
  toFun x :=
    ![x 4,
    x 0,
    x 1 + x 4,
    x 2,
    x 3,
    x 5 + x 8,
    x 6 + x 9,
    x 5 + x 7 + x 8,
    x 6 + x 8 + x 9,
    x 7 + x 9]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ac_rfl
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [smul_eq_mul, mul_add]

/-- The listed sequence of 31 ten-bit parameters for D5. -/
private def path5 : Fin 31 → Point :=
  ![![0,0,0,0,0,1,0,0,0,0],
    ![0,0,0,0,0,1,0,1,0,0],
    ![0,0,0,0,0,1,0,0,0,1],
    ![0,0,0,0,0,1,1,1,1,1],
    ![0,0,0,0,0,0,0,1,1,0],
    ![0,0,0,0,0,1,0,0,1,1],
    ![0,0,0,0,0,0,1,0,0,1],
    ![0,0,0,0,0,0,0,0,0,1],
    ![0,0,0,0,0,0,1,0,1,1],
    ![0,0,0,0,0,1,0,1,1,1],
    ![0,0,0,0,0,0,1,1,0,0],
    ![0,0,0,0,0,0,1,1,1,1],
    ![0,0,0,0,0,1,0,0,1,0],
    ![0,0,0,0,0,0,0,0,1,0],
    ![0,0,0,0,0,1,0,1,1,0],
    ![0,0,0,0,0,0,0,1,1,1],
    ![0,0,0,0,0,1,1,0,0,0],
    ![0,0,0,0,0,1,1,1,1,0],
    ![0,0,0,0,0,0,1,1,0,1],
    ![0,0,0,0,0,0,0,1,0,0],
    ![0,0,0,0,0,0,0,1,0,1],
    ![0,0,0,0,0,0,1,1,1,0],
    ![0,0,0,0,0,1,1,0,0,1],
    ![0,0,0,0,0,1,0,1,0,1],
    ![0,0,0,0,0,1,1,0,1,0],
    ![0,0,0,0,0,0,1,0,0,0],
    ![0,0,0,0,0,0,1,0,1,0],
    ![0,0,0,0,0,1,1,1,0,0],
    ![0,0,0,0,0,1,1,0,1,1],
    ![0,0,0,0,0,0,0,0,1,1],
    ![0,0,0,0,0,1,1,1,0,1]]

theorem high5 : HighOrbit rows5 :=
  high_of_cycle rows5 good5 multiplyX rotate5 path5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem complete5 : Complete rows5 :=
  ⟨good5,shifts5,high5,by decide +kernel,by decide +kernel⟩

end
end LeanPool.ShortBinaryCodes.General.Sharp32.Orbit32
