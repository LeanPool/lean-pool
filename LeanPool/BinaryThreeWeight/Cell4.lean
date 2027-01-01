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

/-! Check chart 4 of the four-point origin case against every packet in its product. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
namespace cell4
open Grid
/-- Encoded points `[0, 28, 35, 48]` of the zero layer in chart 4. -/
def A : List ℕ := [0,28,35,48]
/-- The 5 candidate lists for the layer with tag `p` in chart 4. -/
def B : Pool := [[8,13,55,61],[8,14,52,61],[8,14,53,60],[8,14,54,63],[8,14,55,62]]
theorem B_ok : pool 0 [2,3,13,15] = B := by decide +kernel
/-- The 5 candidate lists for the layer with tag `q` in chart 4. -/
def C : Pool := [[1,7,50,59],[1,7,54,63],[1,7,58,51],[1,7,62,55],[1,11,62,59]]
theorem C_ok : pool 1 [1,3,14,15] = C := by decide +kernel
/-- The 9 candidate lists for the layer with tag `u` in chart 4. -/
def D : Pool := [[1,2,4,8],[1,2,20,24],[1,2,36,40],[1,2,52,56],[1,18,20,8],[1,18,52,40],
    [1,34,36,8],[1,34,52,24],[1,50,52,8]]
theorem D_ok : pool 2 [1,2,4,8] = D := by decide +kernel
/-- The 45 tests in `C` then `D` order for the fixed list `[8, 13, 55, 61]` from `B`. -/
def ts0 : List Test := [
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
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5]
theorem check0 : sweep 1 (combine A [[8,13,55,61]] C D) ts0 = true := by decide +kernel
theorem ok0 : Safe 1 A [[8,13,55,61]] C D := sweep_sound check0
/-- The 45 tests in `C` then `D` order for the fixed list `[8, 14, 52, 61]` from `B`. -/
def ts1 : List Test := [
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
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15]
theorem check1 : sweep 1 (combine A [[8,14,52,61]] C D) ts1 = true := by decide +kernel
theorem ok1 : Safe 1 A [[8,14,52,61]] C D := sweep_sound check1
/-- The 45 tests in `C` then `D` order for the fixed list `[8, 14, 53, 60]` from `B`. -/
def ts2 : List Test := [
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 48,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 48,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15]
theorem check2 : sweep 1 (combine A [[8,14,53,60]] C D) ts2 = true := by decide +kernel
theorem ok2 : Safe 1 A [[8,14,53,60]] C D := sweep_sound check2
/-- The 45 tests in `C` then `D` order for the fixed list `[8, 14, 54, 63]` from `B`. -/
def ts3 : List Test := [
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 48,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 48,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 48,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15]
theorem check3 : sweep 1 (combine A [[8,14,54,63]] C D) ts3 = true := by decide +kernel
theorem ok3 : Safe 1 A [[8,14,54,63]] C D := sweep_sound check3
/-- The 45 tests in `C` then `D` order for the fixed list `[8, 14, 55, 62]` from `B`. -/
def ts4 : List Test := [
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 9,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15,
  .cut 15]
theorem check4 : sweep 1 (combine A [[8,14,55,62]] C D) ts4 = true := by decide +kernel
theorem ok4 : Safe 1 A [[8,14,55,62]] C D := sweep_sound check4
theorem all_ok : Safe 1 A B C D :=
  safe_append ok0 (safe_append ok1 (safe_append ok2 (safe_append ok3 (ok4))))
theorem closed : chartScope 1 [0,28,35,48] ([2,3,13,15],[1,3,14,15],[1,2,4,8]) := by
  apply safe_chart (by decide) (by decide)
  change Safe 1 A (pool 0 [2,3,13,15]) (pool 1 [1,3,14,15]) (pool 2 [1,2,4,8])
  rw [B_ok,C_ok,D_ok]
  exact all_ok
end cell4

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
