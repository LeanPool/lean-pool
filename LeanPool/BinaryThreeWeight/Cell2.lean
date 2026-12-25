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

/-! Check chart 2 of the four-point origin case against every packet in its product. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
namespace cell2
open Grid
/-- Encoded points `[0, 15, 29, 33]` of the zero layer in chart 2. -/
def A : List ℕ := [0,15,29,33]
/-- The 6 candidate lists for the layer with tag `p` in chart 2. -/
def B : Pool := [[8,48,54,61],[8,48,55,60],[8,49,55,61],[8,50,52,61],[8,50,53,60],[8,50,55,62]]
theorem B_ok : pool 0 [2,12,13,15] = B := by decide +kernel
/-- The 4 candidate lists for the layer with tag `q` in chart 2. -/
def C : Pool := [[1,13,2,61],[1,13,6,57],[1,13,10,53],[1,13,14,49]]
theorem C_ok : pool 1 [1,1,2,13] = C := by decide +kernel
/-- The 6 candidate lists for the layer with tag `u` in chart 2. -/
def D : Pool := [[2,5,26,46],[2,5,58,14],[2,21,26,62],[2,21,42,14],[2,21,58,30],[2,37,26,14]]
theorem D_ok : pool 2 [2,5,10,14] = D := by decide +kernel
/-- The 24 tests in `C` then `D` order for the fixed list `[8, 48, 54, 61]` from `B`. -/
def ts0 : List Test := [
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12]
theorem check0 : sweep 1 (combine A [[8,48,54,61]] C D) ts0 = true := by decide +kernel
theorem ok0 : Safe 1 A [[8,48,54,61]] C D := sweep_sound check0
/-- The 24 tests in `C` then `D` order for the fixed list `[8, 48, 55, 60]` from `B`. -/
def ts1 : List Test := [
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3,
  .cut 3]
theorem check1 : sweep 1 (combine A [[8,48,55,60]] C D) ts1 = true := by decide +kernel
theorem ok1 : Safe 1 A [[8,48,55,60]] C D := sweep_sound check1
/-- The 24 tests in `C` then `D` order for the fixed list `[8, 49, 55, 61]` from `B`. -/
def ts2 : List Test := [
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 48,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 17,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 33,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 48,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 17,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 33,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12]
theorem check2 : sweep 1 (combine A [[8,49,55,61]] C D) ts2 = true := by decide +kernel
theorem ok2 : Safe 1 A [[8,49,55,61]] C D := sweep_sound check2
/-- The 24 tests in `C` then `D` order for the fixed list `[8, 50, 52, 61]` from `B`. -/
def ts3 : List Test := [
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12]
theorem check3 : sweep 1 (combine A [[8,50,52,61]] C D) ts3 = true := by decide +kernel
theorem ok3 : Safe 1 A [[8,50,52,61]] C D := sweep_sound check3
/-- The 24 tests in `C` then `D` order for the fixed list `[8, 50, 53, 60]` from `B`. -/
def ts4 : List Test := [
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12]
theorem check4 : sweep 1 (combine A [[8,50,53,60]] C D) ts4 = true := by decide +kernel
theorem ok4 : Safe 1 A [[8,50,53,60]] C D := sweep_sound check4
/-- The 24 tests in `C` then `D` order for the fixed list `[8, 50, 55, 62]` from `B`. -/
def ts5 : List Test := [
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 48,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 18,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 34,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 48,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 18,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 34,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12,
  .cut 12]
theorem check5 : sweep 1 (combine A [[8,50,55,62]] C D) ts5 = true := by decide +kernel
theorem ok5 : Safe 1 A [[8,50,55,62]] C D := sweep_sound check5
theorem all_ok : Safe 1 A B C D :=
  safe_append ok0 (safe_append ok1 (safe_append ok2 (safe_append ok3 (safe_append ok4 (ok5)))))
theorem closed : chartScope 1 [0,15,29,33] ([2,12,13,15],[1,1,2,13],[2,5,10,14]) := by
  apply safe_chart (by decide) (by decide)
  change Safe 1 A (pool 0 [2,12,13,15]) (pool 1 [1,1,2,13]) (pool 2 [2,5,10,14])
  rw [B_ok,C_ok,D_ok]
  exact all_ok
end cell2

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
