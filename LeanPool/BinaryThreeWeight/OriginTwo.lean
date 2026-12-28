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
public import LeanPool.BinaryThreeWeight.Cell5
public import LeanPool.BinaryThreeWeight.Cell6
public import LeanPool.BinaryThreeWeight.Cell7
public import LeanPool.BinaryThreeWeight.Cell8

/-! Close the two-point origin case using the four six-point charts. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
open Grid Anchor

theorem two_impossible : Impossible (-1) := by
  apply chart_two
  · intro v h
    simp only [sixCharts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact cell5.closed
    · exact cell6.closed
  intro v h
  simp only [longCharts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact cell7.closed
  · exact cell8.closed

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
