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

public import LeanPool.ShortBinaryCodes.Fit32

/-! Check the inverse position table, both six-point parities and the
twenty residual positions on each of the eleven generators. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Class32
open Sep32 Clique32
noncomputable section

theorem case0 : Align (15737,88638,176797,368336,411893) rows3 := by
  refine ⟨![1,12,11,28,7,29], ![18,5,2,19,9,15],
    ![3,21,14,24,30,8,4,25,20,31,23,22,26,27,10,16,6,17,13,0],
    ![31,0,8,12,18,7,28,4,17,10,26,2,1,30,14,11,27,29,6,9,20,13,23,22,15,19,24,25,3,5,16,21],
    ![0,1,1,1,0,1,0,0,0,0,0], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem case1 : Align (15737,91975,167908,369577,423308) rows3 := by
  refine ⟨![1,12,11,28,7,29], ![15,5,2,19,9,18],
    ![3,21,14,24,30,8,4,25,20,31,23,22,26,27,10,16,6,17,13,0],
    ![31,0,8,12,18,7,28,4,17,10,26,2,1,30,14,6,27,29,11,9,20,13,23,22,15,19,24,25,3,5,16,21],
    ![0,1,1,1,0,1,0,0,0,0,0], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem case2 : Align (16057,169191,217909,288244,368480) rows5 := by
  refine ⟨![8,1,23,4,31,5], ![6,21,29,3,7,10],
    ![20,16,11,15,28,24,25,17,14,2,12,19,13,18,0,26,22,27,30,9],
    ![26,1,21,9,3,5,6,10,0,31,11,14,22,24,20,15,13,19,25,23,12,7,28,2,17,18,27,29,16,8,30,4],
    ![0,1,1,0,0,1,0,0,1,0,1], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem case3 : Align (16057,174686,224652,285517,369113) rows5 := by
  refine ⟨![8,1,23,4,31,5], ![10,21,29,3,7,6],
    ![20,16,11,15,28,24,25,17,14,2,12,19,13,18,0,26,22,27,30,9],
    ![26,1,21,9,3,5,11,10,0,31,6,14,22,24,20,15,13,19,25,23,12,7,28,2,17,18,27,29,16,8,30,4],
    ![0,1,1,0,0,1,0,0,1,0,1], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem case4 : Align (23925,111159,200406,276699,449200) rows3 := by
  refine ⟨![1,28,7,11,29,12], ![15,9,19,18,5,2],
    ![14,20,30,4,25,3,31,8,24,21,26,16,17,23,27,6,0,10,22,13],
    ![28,0,11,17,15,10,27,2,19,7,29,3,5,31,12,6,23,24,9,8,13,21,30,25,20,16,22,26,1,4,14,18],
    ![0,1,1,1,0,0,0,1,0,0,1], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem case5 : Align (23925,126786,218019,288174,427973) rows3 := by
  refine ⟨![1,28,7,11,29,12], ![2,9,19,18,5,15],
    ![14,20,30,4,25,3,31,8,24,21,26,16,17,23,27,6,0,10,22,13],
    ![28,0,6,17,15,10,27,2,19,7,29,3,5,31,12,11,23,24,9,8,13,21,30,25,20,16,22,26,1,4,14,18],
    ![0,1,1,1,0,0,0,1,0,0,1], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem case6 : Align (24378,307704,346844,442995,484754) rows5 := by
  refine ⟨![1,31,23,8,4,5], ![6,3,21,7,10,29],
    ![26,0,9,18,27,12,30,13,22,19,14,15,17,2,11,25,24,28,20,16],
    ![13,0,25,7,4,5,6,9,3,14,10,26,17,19,22,23,31,24,15,21,30,8,20,2,28,27,12,16,29,11,18,1],
    ![0,1,1,0,0,0,0,1,1,1,1], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem case7 : Align (24378,323266,333286,433481,473768) rows5 := by
  refine ⟨![1,31,23,8,4,5], ![29,3,21,7,10,6],
    ![26,0,9,18,27,12,30,13,22,19,14,15,17,2,11,25,24,28,20,16],
    ![13,0,25,7,4,5,11,9,3,14,10,26,17,19,22,23,31,24,15,21,30,8,20,2,28,27,12,16,29,6,18,1],
    ![0,1,1,0,0,0,0,1,1,1,1], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem case8 : Align (24492,173294,246629,298737,374057) rows5 := by
  refine ⟨![1,31,5,23,8,4], ![3,7,21,29,10,6],
    ![16,17,15,14,24,25,28,20,11,2,30,13,0,22,19,26,27,18,9,12],
    ![24,0,21,6,5,2,11,7,4,30,10,20,31,23,15,14,12,13,29,26,19,8,25,3,16,17,27,28,18,9,22,1],
    ![0,0,0,1,1,0,1,0,1,1,1], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem case9 : Align (24492,195394,236745,315741,387717) rows5 := by
  refine ⟨![1,31,5,23,8,4], ![6,7,21,29,10,3],
    ![16,17,15,14,24,25,28,20,11,2,30,13,0,22,19,26,27,18,9,12],
    ![24,0,21,11,5,2,6,7,4,30,10,20,31,23,15,14,12,13,29,26,19,8,25,3,16,17,27,28,18,9,22,1],
    ![0,0,0,1,1,0,1,0,1,1,1], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem case10 : Align (30067,114322,185076,277053,467159) rows3 := by
  refine ⟨![1,12,28,7,29,11], ![9,5,2,18,19,15],
    ![16,26,13,17,6,0,23,22,27,10,24,14,21,31,20,8,30,4,25,3],
    ![17,0,8,31,29,7,16,3,27,6,21,5,1,14,23,11,12,15,9,10,26,24,19,18,22,30,13,20,2,4,28,25],
    ![0,1,0,1,0,1,1,0,1,0,0], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem case11 : Align (30067,117729,173959,282446,480676) rows3 := by
  refine ⟨![1,12,28,7,29,11], ![15,5,2,18,19,9],
    ![16,26,13,17,6,0,23,22,27,10,24,14,21,31,20,8,30,4,25,3],
    ![17,0,8,31,29,7,16,3,27,11,21,5,1,14,23,6,12,15,9,10,26,24,19,18,22,30,13,20,2,4,28,25],
    ![0,1,0,1,0,1,1,0,1,0,0], ?_, ?_⟩
  · unfold IndexOK
    decide +kernel
  · unfold RowsOK
    decide +kernel

theorem cells {s : Bundle} (h : s ∈ solutions) : Align s rows3 ∨ Align s rows5 := by
  simp only [solutions,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl case0
  · exact .inl case1
  · exact .inr case2
  · exact .inr case3
  · exact .inl case4
  · exact .inl case5
  · exact .inr case6
  · exact .inr case7
  · exact .inr case8
  · exact .inr case9
  · exact .inl case10
  · exact .inl case11

end
end LeanPool.ShortBinaryCodes.General.Class32
