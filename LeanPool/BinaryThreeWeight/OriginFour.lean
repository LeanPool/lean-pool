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

public import LeanPool.BinaryThreeWeight.Branch
public import LeanPool.BinaryThreeWeight.QuadTrial
public import LeanPool.BinaryThreeWeight.Cell0
public import LeanPool.BinaryThreeWeight.Cell1
public import LeanPool.BinaryThreeWeight.Cell2
public import LeanPool.BinaryThreeWeight.Cell3
public import LeanPool.BinaryThreeWeight.Cell4

/-! Close the four-point origin case using the five four-point charts. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
open Grid Anchor

theorem close_quads : ∀ v ∈ quadCharts, chartScope 1 v.1 v.2 := by
  intro v h
  simp only [quadCharts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact cell0.closed
  · exact cell1.closed
  · exact cell2.closed
  · exact cell3.closed
  · exact cell4.closed

theorem four_impossible : Impossible 1 := by
  apply minimize _ score
  intro P D c m mn
  obtain ⟨v,h,im,rep⟩ := project_quad c mn
  exact close_quads v h _ _ c m im rep

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
