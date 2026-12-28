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

public import LeanPool.BinaryThreeWeight.Dispatch

/-! Check chart 1 of the four-point origin case against every packet in its product. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
namespace cell1
open Grid
/-- Encoded points `[0, 15, 18, 24]` of the zero layer in chart 1. -/
def A : List ℕ := [0,15,18,24]
/-- The 7 candidate lists for the layer with tag `p` in chart 1. -/
def B : Pool := [[4,8,48,57],[4,8,49,56],[4,8,50,59],[4,8,51,58],[4,10,48,59],[4,10,49,58],
    [4,11,49,59]]
theorem B_ok : pool 0 [1,2,12,14] = B := by decide +kernel
/-- The 7 candidate lists for the layer with tag `q` in chart 1. -/
def C : Pool := [[1,2,48,54],[1,2,52,50],[1,2,56,62],[1,2,60,58],[1,10,48,62],[1,10,52,58],
    [1,14,52,62]]
theorem C_ok : pool 1 [1,2,12,14] = C := by decide +kernel
/-- The 5 candidate lists for the layer with tag `u` in chart 1. -/
def D : Pool := [[5,23,10,29],[5,23,42,61],[5,23,58,45],[5,39,58,29],[5,55,42,29]]
theorem D_ok : pool 2 [5,7,10,13] = D := by decide +kernel
/-- The 35 tests in `C` then `D` order for the fixed list `[4, 8, 48, 57]` from `B`. -/
def ts0 : List Test := [
  .cut 31,
  .cut 31,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 31,
  .cut 32,
  .cut 50,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 56,
  .cut 32,
  .cut 40,
  .cut 40,
  .cut 24,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 31,
  .cut 31,
  .cut 40,
  .cut 24,
  .cut 31,
  .cut 32,
  .cut 50,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 32,
  .cut 50,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5]
theorem check0 : sweep 1 (combine A [[4,8,48,57]] C D) ts0 = true := by decide +kernel
theorem ok0 : Safe 1 A [[4,8,48,57]] C D := sweep_sound check0
/-- The 35 tests in `C` then `D` order for the fixed list `[4, 8, 49, 56]` from `B`. -/
def ts1 : List Test := [
  .cut 32,
  .cut 50,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 56,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 32,
  .cut 40,
  .cut 40,
  .cut 24,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 32,
  .cut 50,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5]
theorem check1 : sweep 1 (combine A [[4,8,49,56]] C D) ts1 = true := by decide +kernel
theorem ok1 : Safe 1 A [[4,8,49,56]] C D := sweep_sound check1
/-- The 35 tests in `C` then `D` order for the fixed list `[4, 8, 50, 59]` from `B`. -/
def ts2 : List Test := [
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .cut 34,
  .cut 34,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 32,
  .cut 40,
  .cut 18,
  .cut 24,
  .cut 34,
  .cut 32,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[(0,6),(1,6),(0,1),(2,6),(3,6),(2,3)],[]⟩),
  .cut 18,
  .cut 34,
  .cut 34,
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1),(2,6),(3,6),(2,3),(4,6),(5,6),(4,5)],[],[]⟩),
  .cut 18,
  .cut 34,
  .cut 34,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5]
theorem check2 : sweep 1 (combine A [[4,8,50,59]] C D) ts2 = true := by decide +kernel
theorem ok2 : Safe 1 A [[4,8,50,59]] C D := sweep_sound check2
/-- The 35 tests in `C` then `D` order for the fixed list `[4, 8, 51, 58]` from `B`. -/
def ts3 : List Test := [
  .cut 31,
  .cut 31,
  .cut 18,
  .cut 34,
  .cut 31,
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .cut 34,
  .cut 34,
  .cut 32,
  .cut 40,
  .cut 18,
  .cut 24,
  .cut 34,
  .cut 31,
  .cut 31,
  .cut 18,
  .cut 24,
  .cut 31,
  .cut 32,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[(0,6),(1,6),(0,1),(2,6),(3,6),(2,3)],[]⟩),
  .cut 18,
  .cut 34,
  .cut 34,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5]
theorem check3 : sweep 1 (combine A [[4,8,51,58]] C D) ts3 = true := by decide +kernel
theorem ok3 : Safe 1 A [[4,8,51,58]] C D := sweep_sound check3
/-- The 35 tests in `C` then `D` order for the fixed list `[4, 10, 48, 59]` from `B`. -/
def ts4 : List Test := [
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 56,
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 56,
  .cut 32,
  .cut 40,
  .cut 40,
  .cut 24,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[(6,6),(0,6),(1,6),(0,1)],[(6,6),(0,6),(1,6),(0,1)]⟩),
  .cut 32,
  .cut 40,
  .cut 40,
  .cut 24,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[(6,6),(0,6),(1,6),(0,1)],[(6,6),(0,6),(1,6),(0,1)]⟩),
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5]
theorem check4 : sweep 1 (combine A [[4,10,48,59]] C D) ts4 = true := by decide +kernel
theorem ok4 : Safe 1 A [[4,10,48,59]] C D := sweep_sound check4
/-- The 35 tests in `C` then `D` order for the fixed list `[4, 10, 49, 58]` from `B`. -/
def ts5 : List Test := [
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 56,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 32,
  .cut 40,
  .cut 40,
  .cut 24,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1),(2,6),(3,6),(2,3),(4,6),(5,6),(4,5)],[],[]⟩),
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5]
theorem check5 : sweep 1 (combine A [[4,10,49,58]] C D) ts5 = true := by decide +kernel
theorem ok5 : Safe 1 A [[4,10,49,58]] C D := sweep_sound check5
/-- The 35 tests in `C` then `D` order for the fixed list `[4, 11, 49, 59]` from `B`. -/
def ts6 : List Test := [
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5]
theorem check6 : sweep 1 (combine A [[4,11,49,59]] C D) ts6 = true := by decide +kernel
theorem ok6 : Safe 1 A [[4,11,49,59]] C D := sweep_sound check6
theorem all_ok : Safe 1 A B C D :=
  safe_append ok0
    (safe_append ok1
      (safe_append ok2
        (safe_append ok3
          (safe_append ok4
            (safe_append ok5 (ok6))))))
theorem closed : chartScope 1 [0,15,18,24] ([1,2,12,14],[1,2,12,14],[5,7,10,13]) := by
  apply safe_chart (by decide) (by decide)
  change Safe 1 A (pool 0 [1,2,12,14]) (pool 1 [1,2,12,14]) (pool 2 [5,7,10,13])
  rw [B_ok,C_ok,D_ok]
  exact all_ok
end cell1

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
