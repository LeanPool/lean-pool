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

/-! Check chart 0 of the four-point origin case against every packet in its product. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
namespace cell0
open Grid
/-- Encoded points `[0, 3, 9, 17]` of the zero layer in chart 0. -/
def A : List ℕ := [0,3,9,17]
/-- The 5 candidate lists for the layer with tag `p` in chart 0. -/
def B : Pool := [[4,21,32,42],[4,22,32,41],[4,22,33,40],[4,22,34,43],[4,22,35,42]]
theorem B_ok : pool 0 [1,5,8,10] = B := by decide +kernel
/-- The 6 candidate lists for the layer with tag `q` in chart 0. -/
def C : Pool := [[16,19,35,59],[16,19,39,63],[16,19,47,55],[16,23,39,59],[16,23,47,51],
    [16,31,47,59]]
theorem C_ok : pool 1 [4,7,11,15] = C := by decide +kernel
/-- The 6 candidate lists for the layer with tag `u` in chart 0. -/
def D : Pool := [[4,8,11,28],[4,8,43,60],[4,8,59,44],[4,24,59,60],[4,40,43,28],[4,56,59,28]]
theorem D_ok : pool 2 [4,8,11,12] = D := by decide +kernel
/-- The 36 tests in `C` then `D` order for the fixed list `[4, 21, 32, 42]` from `B`. -/
def ts0 : List Test := [
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 28,
  .cut 28,
  .cut 17,
  .cut 36,
  .cut 28,
  .cut 36,
  .cut 32,
  .cut 36,
  .cut 17,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 32,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 17,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 36,
  .cut 36,
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 17,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10,
  .cut 10]
theorem check0 : sweep 1 (combine A [[4,21,32,42]] C D) ts0 = true := by decide +kernel
theorem ok0 : Safe 1 A [[4,21,32,42]] C D := sweep_sound check0
/-- The 36 tests in `C` then `D` order for the fixed list `[4, 22, 32, 41]` from `B`. -/
def ts1 : List Test := [
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 28,
  .cut 28,
  .cut 18,
  .cut 36,
  .cut 28,
  .cut 36,
  .cut 32,
  .cut 36,
  .cut 18,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 32,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 18,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 36,
  .cut 36,
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9]
theorem check1 : sweep 1 (combine A [[4,22,32,41]] C D) ts1 = true := by decide +kernel
theorem ok1 : Safe 1 A [[4,22,32,41]] C D := sweep_sound check1
/-- The 36 tests in `C` then `D` order for the fixed list `[4, 22, 33, 40]` from `B`. -/
def ts2 : List Test := [
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 28,
  .cut 28,
  .cut 18,
  .cut 36,
  .cut 28,
  .cut 36,
  .cut 32,
  .cut 36,
  .cut 18,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 32,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 36,
  .cut 36]
theorem check2 : sweep 1 (combine A [[4,22,33,40]] C D) ts2 = true := by decide +kernel
theorem ok2 : Safe 1 A [[4,22,33,40]] C D := sweep_sound check2
/-- The 36 tests in `C` then `D` order for the fixed list `[4, 22, 34, 43]` from `B`. -/
def ts3 : List Test := [
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 28,
  .cut 28,
  .cut 36,
  .cut 36,
  .cut 28,
  .cut 36,
  .cut 32,
  .cut 36,
  .cut 36,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 32,
  .cut 50,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 36,
  .cut 36,
  .cut 32,
  .cut 50,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9]
theorem check3 : sweep 1 (combine A [[4,22,34,43]] C D) ts3 = true := by decide +kernel
theorem ok3 : Safe 1 A [[4,22,34,43]] C D := sweep_sound check3
/-- The 36 tests in `C` then `D` order for the fixed list `[4, 22, 35, 42]` from `B`. -/
def ts4 : List Test := [
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 4,
  .cut 28,
  .cut 28,
  .cut 36,
  .cut 36,
  .cut 28,
  .cut 36,
  .cut 32,
  .cut 36,
  .cut 36,
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 13,
  .cut 32,
  .cut 50,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 24,
  .cut 36,
  .cut 24,
  .cut 32,
  .cut 50,
  .cut 60,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 36,
  .cut 36]
theorem check4 : sweep 1 (combine A [[4,22,35,42]] C D) ts4 = true := by decide +kernel
theorem ok4 : Safe 1 A [[4,22,35,42]] C D := sweep_sound check4
theorem all_ok : Safe 1 A B C D :=
  safe_append ok0 (safe_append ok1 (safe_append ok2 (safe_append ok3 (ok4))))
theorem closed : chartScope 1 [0,3,9,17] ([1,5,8,10],[4,7,11,15],[4,8,11,12]) := by
  apply safe_chart (by decide) (by decide)
  change Safe 1 A (pool 0 [1,5,8,10]) (pool 1 [4,7,11,15]) (pool 2 [4,8,11,12])
  rw [B_ok,C_ok,D_ok]
  exact all_ok
end cell0

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
