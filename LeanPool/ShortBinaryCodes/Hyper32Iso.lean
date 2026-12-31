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

public import LeanPool.ShortBinaryCodes.Hyper32Base
import Mathlib.Tactic.FinCases

/-! One self-complementary class occurs in both parent families. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32

/-- Coordinate permutation identifying the hyperplane shared by the two parent types. -/
def matchPerm : P where
  toFun := ![0,1,29,28,22,23,11,10,17,16,12,13,7,6,26,27,25,24,4,5,15,14,18,19,8,9,21,20,30,31,3,2]
  invFun := ![0,1,31,30,18,19,13,12,24,25,7,6,10,11,21,20,9,8,22,23,27,26,4,5,17,16,14,15,3,2,28,29]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Generators obtained by eliminating the first pivot of the second block. -/
private def gen (r : Rows) := row (axis r second 5) 0

open scoped Classical in
private theorem images (i : Fin 10) :
    pull matchPerm (gen rows5 i) ∈ cut rows3 second 5 := by
  let E := cut rows3 second 5
  have mem (j : Fin 10) : gen rows3 j ∈ E := row_mem (axis rows3 second 5) 0 j
  fin_cases i
  · change pull matchPerm (gen rows5 0) ∈ E
    have e : pull matchPerm (gen rows5 0) = gen rows3 0 + gen rows3 1 + gen rows3 3 + gen rows3 4 :=
      funext (by decide +kernel)
    rw [e]
    exact E.add_mem (E.add_mem (E.add_mem (mem 0) (mem 1)) (mem 3)) (mem 4)
  · change pull matchPerm (gen rows5 1) ∈ E
    have e : pull matchPerm (gen rows5 1) = gen rows3 2 :=
      funext (by decide +kernel)
    rw [e]
    exact mem 2
  · change pull matchPerm (gen rows5 2) ∈ E
    have e : pull matchPerm (gen rows5 2) = gen rows3 1 + gen rows3 2 :=
      funext (by decide +kernel)
    rw [e]
    exact E.add_mem (mem 1) (mem 2)
  · change pull matchPerm (gen rows5 3) ∈ E
    have e : pull matchPerm (gen rows5 3) = gen rows3 1 + gen rows3 4 :=
      funext (by decide +kernel)
    rw [e]
    exact E.add_mem (mem 1) (mem 4)
  · change pull matchPerm (gen rows5 4) ∈ E
    have e : pull matchPerm (gen rows5 4) = gen rows3 1 + gen rows3 2 + gen rows3 3 + gen rows3 4 :=
      funext (by decide +kernel)
    rw [e]
    exact E.add_mem (E.add_mem (E.add_mem (mem 1) (mem 2)) (mem 3)) (mem 4)
  · change pull matchPerm (gen rows5 5) ∈ E
    have e : pull matchPerm (gen rows5 5) = gen rows3 5 :=
      funext (by decide +kernel)
    rw [e]
    exact mem 5
  · change pull matchPerm (gen rows5 6) ∈ E
    have e : pull matchPerm (gen rows5 6) =
        gen rows3 3 + gen rows3 4 + gen rows3 6 + gen rows3 7 +
          gen rows3 9 :=
      funext (by decide +kernel)
    rw [e]
    exact E.add_mem (E.add_mem (E.add_mem (E.add_mem (mem 3) (mem 4)) (mem 6)) (mem 7)) (mem 9)
  · change pull matchPerm (gen rows5 7) ∈ E
    have e : pull matchPerm (gen rows5 7) =
        gen rows3 2 + gen rows3 3 + gen rows3 7 + gen rows3 8 +
          gen rows3 9 :=
      funext (by decide +kernel)
    rw [e]
    exact E.add_mem (E.add_mem (E.add_mem (E.add_mem (mem 2) (mem 3)) (mem 7)) (mem 8)) (mem 9)
  · change pull matchPerm (gen rows5 8) ∈ E
    have e : pull matchPerm (gen rows5 8) =
        gen rows3 2 + gen rows3 3 + gen rows3 4 + gen rows3 6 +
          gen rows3 7 + gen rows3 8 + gen rows3 9 :=
      funext (by decide +kernel)
    rw [e]
    exact E.add_mem (E.add_mem (E.add_mem
      (E.add_mem (E.add_mem (E.add_mem (mem 2) (mem 3)) (mem 4)) (mem 6))
      (mem 7)) (mem 8)) (mem 9)
  · change pull matchPerm (gen rows5 9) ∈ E
    have e : pull matchPerm (gen rows5 9) = gen rows3 1 + gen rows3 4 + gen rows3 8 + gen rows3 9 :=
      funext (by decide +kernel)
    rw [e]
    exact E.add_mem (E.add_mem (E.add_mem (mem 1) (mem 4)) (mem 8)) (mem 9)

theorem identified : Carries (cut rows5 second 5) (cut rows3 second 5) matchPerm := by
  let X := cut rows5 second 5
  let Y := cut rows3 second 5
  let Z := X.map (pull matchPerm).toLinearMap
  have eq : Equivalent X Z := ⟨matchPerm,mem_map_pull matchPerm X⟩
  have le : X ≤ Y.comap (pull matchPerm).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact images i
  have k : Module.finrank B Z = Module.finrank B Y :=
    eq.finrank.symm.trans ((cut_rank rows5 good5 second 5).2.trans
      (cut_rank rows3 good3 second 5).2.symm)
  have he : Z = Y := Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr le) k
  change Carries X Y matchPerm
  rw [← he]
  exact mem_map_pull matchPerm X

theorem shared : Equivalent (cut rows5 second 5) (cut rows3 second 5) :=
  ⟨matchPerm,identified⟩

end
end LeanPool.ShortBinaryCodes.General.Hyper32
