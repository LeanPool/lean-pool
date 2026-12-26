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

public import LeanPool.BinaryThreeWeight.Packet
import Mathlib.Tactic.FinCases

/-! Every concrete layer supplies a list of character indices. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
open Finset

open scoped Classical in
/-- The coordinate vector supported at position `i`. -/
def basis (i : Fin 6) : K := fun j => if j = i then 1 else 0
/-- Encode the six values of a point on the coordinate basis. -/
def numberPt (v : Point) := code fun j => v (basis j)

/-- The binary dot product of two vectors of length six. -/
def eval6 (x z : K) :=
  z 0*x 0 + z 1*x 1 + z 2*x 2 + z 3*x 3 + z 4*x 4 + z 5*x 5

private theorem char_aux : ∀ x z : Ix, chi x.val z = bitSign (eval6 (vec x) (vec z)) := by
  decide +kernel

theorem chi_eq (v : Point) (z : Ix) : chi (numberPt v) z = bitSign (v (vec z)) := by
  have spread (a : K) : a = a 0 • basis 0 + a 1 • basis 1 + a 2 • basis 2 +
      a 3 • basis 3 + a 4 • basis 4 + a 5 • basis 5 := by
    funext i
    fin_cases i <;> simp [basis]
  have h (a : K) : v a = eval6 (fun j => v (basis j)) a := by
    conv_lhs => rw [spread a]
    simp only [map_add,map_smul,smul_eq_mul,eval6]
  rw [numberPt,h]
  obtain ⟨x,hx⟩ := enumK.surjective (fun j => v (basis j))
  change vec x = _ at hx
  rw [← hx,code_vec,char_aux]

open scoped Classical in
theorem encode_list (S : Finset Point) : Encodes S (S.toList.map numberPt) := by
  intro z
  simp only [fourier,List.map_map,Function.comp_def,chi_eq]
  exact Finset.sum_map_toList _ _

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
