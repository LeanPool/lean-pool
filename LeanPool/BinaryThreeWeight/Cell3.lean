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

/-! Check chart 3 of the four-point origin case against every packet in its product. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
namespace cell3
open Grid
/-- Encoded points `[0, 23, 28, 35]` of the zero layer in chart 3. -/
def A : List ℕ := [0,23,28,35]
/-- The 7 candidate lists for the layer with tag `p` in chart 3. -/
def B : Pool := [[8,41,52,61],[8,41,53,60],[8,41,54,63],[8,41,55,62],[8,42,55,61],[8,43,54,61],
    [8,43,55,60]]
theorem B_ok : pool 0 [2,10,13,15] = B := by decide +kernel
/-- The 6 candidate lists for the layer with tag `q` in chart 3. -/
def C : Pool := [[1,7,21,59],[1,7,25,55],[1,7,29,51],[1,11,25,59],[1,15,25,63],[1,15,29,59]]
theorem C_ok : pool 1 [1,3,5,15] = C := by decide +kernel
/-- The 6 candidate lists for the layer with tag `u` in chart 3. -/
def D : Pool := [[2,4,22,56],[2,4,38,8],[2,4,54,24],[2,20,38,24],[2,36,54,56],[2,52,38,56]]
theorem D_ok : pool 2 [2,4,6,8] = D := by decide +kernel
/-- The 36 tests in `C` then `D` order for the fixed list `[8, 41, 52, 61]` from `B`. -/
def ts0 : List Test := [
  .cut 40,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 56,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 56,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 60,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 44,
  .cut 44]
theorem check0 : sweep 1 (combine A [[8,41,52,61]] C D) ts0 = true := by decide +kernel
theorem ok0 : Safe 1 A [[8,41,52,61]] C D := sweep_sound check0
/-- The 36 tests in `C` then `D` order for the fixed list `[8, 41, 53, 60]` from `B`. -/
def ts1 : List Test := [
  .cut 40,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 56,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 56,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 60,
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[],[]⟩),
  .cut 44,
  .cut 44]
theorem check1 : sweep 1 (combine A [[8,41,53,60]] C D) ts1 = true := by decide +kernel
theorem ok1 : Safe 1 A [[8,41,53,60]] C D := sweep_sound check1
/-- The 36 tests in `C` then `D` order for the fixed list `[8, 41, 54, 63]` from `B`. -/
def ts2 : List Test := [
  .cut 40,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .cut 18,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[(6,6),(0,6),(1,6),(0,1)],[(6,6),(3,6),(5,6),(3,5)]⟩),
  .cut 18,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[(6,6),(0,6),(1,6),(0,1)],[(6,6),(3,6),(5,6),(3,5)]⟩),
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 56,
  .cut 18,
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .cut 18,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .cut 18,
  .cut 44,
  .cut 18]
theorem check2 : sweep 1 (combine A [[8,41,54,63]] C D) ts2 = true := by decide +kernel
theorem ok2 : Safe 1 A [[8,41,54,63]] C D := sweep_sound check2
/-- The 36 tests in `C` then `D` order for the fixed list `[8, 41, 55, 62]` from `B`. -/
def ts3 : List Test := [
  .cut 40,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .cut 18,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[(6,6),(0,6),(1,6),(0,1)],[(6,6),(3,6),(5,6),(3,5)]⟩),
  .cut 18,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[(6,6),(0,6),(1,6),(0,1)],[(6,6),(3,6),(5,6),(3,5)]⟩),
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .cut 56,
  .cut 18,
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .cut 18,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 18,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .cut 6,
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .close (.done ⟨[(6,6),(1,6),(0,1),(2,6),(3,6),(0,3),(2,4),(3,4),(5,6),(0,5),(3,5),(4,5)],[],[]⟩),
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .cut 18,
  .cut 44,
  .cut 18]
theorem check3 : sweep 1 (combine A [[8,41,55,62]] C D) ts3 = true := by decide +kernel
theorem ok3 : Safe 1 A [[8,41,55,62]] C D := sweep_sound check3
/-- The 36 tests in `C` then `D` order for the fixed list `[8, 42, 55, 61]` from `B`. -/
def ts4 : List Test := [
  .cut 40,
  .cut 17,
  .close (.fork 25 [.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[(1,6),(1,2),(4,6),(2,4)]⟩,.done ⟨[],
      [(6,6),(0,6),(1,6),(0,1)],[(1,6),(1,2),(4,6),(2,4)]⟩,.fork 26 [.fork 27 [.done ⟨[(0,6),(0,
      2),(5,6),(2,5)],[],[]⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],
      []⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],[]⟩,.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],
      [(6,6),(2,6),(5,6),(2,5)]⟩],.done ⟨[(3,6),(4,6),(3,5),(4,5)],
      [(2,6),(0,2),(3,6),(0,3),(5,6),(0,5)],[]⟩,.done ⟨[(3,6),(4,6),(3,5),(4,5)],
      [(2,6),(0,2),(3,6),(0,3),(5,6),(0,5)],[]⟩,.done ⟨[(0,6),(0,2),(3,6),(2,3)],[],[]⟩],
      .done ⟨[],[(0,6),(0,1),(2,6),(1,2)],[]⟩]),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[(0,6),(1,6),(0,1),(2,6),(3,6),(2,3)],[]⟩),
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[(0,6),(1,6),(0,1),(2,6),(3,6),(2,3)],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1),(2,6),(3,6),(2,3),(4,6),(5,6),(4,5)],[],[]⟩),
  .cut 17,
  .cut 56,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1),(2,6),(3,6),(2,3),(4,6),(5,6),(4,5)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1),(2,6),(3,6),(2,3),(4,6),(5,6),(4,5)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1),(2,6),(3,6),(2,3),(4,6),(5,6),(4,5)],[],[]⟩),
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .cut 17,
  .cut 46,
  .cut 46,
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .close (.done ⟨[(6,6),(2,6),(3,6),(2,3)],[(0,6),(1,6),(0,1),(2,6),(3,6),(2,3)],[]⟩),
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .cut 5,
  .close (.done ⟨[(6,6),(1,6),(0,1),(2,6),(0,3),(2,3),(5,6),(0,5)],[],[]⟩),
  .cut 17,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1),(2,6),(3,6),(2,3),(4,6),(5,6),(4,5)],[],[]⟩),
  .cut 60,
  .cut 58,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1),(2,6),(3,6),(2,3),(4,6),(5,6),(4,5)],[],[]⟩),
  .close (.fork 25 [.fork 26 [.done ⟨[(0,6),(0,2),(3,6),(2,3)],[],
      []⟩,.done ⟨[(0,6),(1,6),(0,2),(1,2)],[(6,6),(2,6),(4,6),(2,4),(5,6),(2,5)],
      [(6,6),(0,6),(1,6),(2,6),(0,2),(1,2),(4,6),(2,4)]⟩,.fork 27 [.done ⟨[(0,6),(0,2),(5,6),(2,
      5)],[],[]⟩,.fork 29 [.done ⟨[],[(0,6),(0,1),(5,6),(1,5)],
      []⟩,.done ⟨[(6,6),(0,6),(1,6),(0,1)],[(6,6),(0,6),(1,6),(0,1)],
      [(6,6),(1,6),(5,6),(1,5)]⟩,.fork 30 [.done ⟨[(3,6),(0,3)],[],[]⟩,.done ⟨[(3,6),(0,3)],[],
      []⟩,.done ⟨[(3,6),(0,3)],[],[]⟩,.done ⟨[(3,6),(4,6),(3,5),(4,5)],
      [(2,6),(0,2),(5,6),(0,5)],[]⟩],.done ⟨[(0,6),(0,1),(5,6),(1,5)],[],[]⟩],.done ⟨[],
      [(6,6),(0,6),(1,6),(0,1)],[(6,6),(2,6),(5,6),(2,5)]⟩,.done ⟨[],[(3,6),(2,3),(5,6),(2,5)],
      []⟩],.done ⟨[(0,6),(1,6),(0,2),(1,2)],[(6,6),(2,6),(4,6),(2,4),(5,6),(2,5)],
      [(6,6),(0,6),(1,6),(2,6),(0,2),(1,2),(4,6),(2,4)]⟩],
      .fork 26 [.done ⟨[(0,6),(0,2),(3,6),(2,3)],[],[]⟩,.fork 27 [.done ⟨[],
      [(3,6),(2,3),(5,6),(2,5)],[]⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],
      []⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],[]⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],[]⟩],
      .done ⟨[(0,6),(1,6),(0,2),(1,2)],[(6,6),(2,6),(4,6),(2,4),(5,6),(2,5)],
      [(6,6),(0,6),(1,6),(2,6),(0,2),(1,2),(4,6),(2,4)]⟩,.fork 27 [.done ⟨[],
      [(6,6),(0,6),(1,6),(0,1)],[(6,6),(2,6),(5,6),(2,5)]⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],
      []⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],[]⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],[]⟩]],
      .fork 26 [.done ⟨[(0,6),(0,2),(3,6),(2,3)],[],[]⟩,.done ⟨[(0,6),(1,6),(0,2),(1,2)],
      [(6,6),(2,6),(4,6),(2,4),(5,6),(2,5)],
      [(6,6),(0,6),(1,6),(2,6),(0,2),(1,2),(4,6),(2,4)]⟩,.fork 27 [.done ⟨[],
      [(6,6),(0,6),(1,6),(0,1)],[(6,6),(2,6),(5,6),(2,5)]⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],
      []⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],[]⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],[]⟩],
      .done ⟨[(0,6),(1,6),(0,2),(1,2)],[(6,6),(2,6),(4,6),(2,4),(5,6),(2,5)],
      [(6,6),(0,6),(1,6),(2,6),(0,2),(1,2),(4,6),(2,4)]⟩],
      .fork 26 [.done ⟨[(0,6),(0,2),(3,6),(2,3)],[],[]⟩,.fork 27 [.done ⟨[],
      [(6,6),(0,6),(1,6),(0,1)],[(6,6),(2,6),(5,6),(2,5)]⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],
      []⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],[]⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],[]⟩],
      .done ⟨[(0,6),(1,6),(0,2),(1,2)],[(6,6),(2,6),(4,6),(2,4),(5,6),(2,5)],
      [(6,6),(0,6),(1,6),(2,6),(0,2),(1,2),(4,6),(2,4)]⟩,.fork 27 [.done ⟨[],
      [(3,6),(2,3),(5,6),(2,5)],[]⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],
      []⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],[]⟩,.done ⟨[(0,6),(0,2),(5,6),(2,5)],[],[]⟩]]]),
  .cut 17,
  .close (.done ⟨[(2,3),(4,6),(2,4),(3,4)],[],[]⟩),
  .close (.done ⟨[(2,3),(4,6),(2,4),(3,4)],[],[]⟩),
  .cut 44,
  .cut 44]
theorem check4 : sweep 1 (combine A [[8,42,55,61]] C D) ts4 = true := by decide +kernel
theorem ok4 : Safe 1 A [[8,42,55,61]] C D := sweep_sound check4
/-- The 36 tests in `C` then `D` order for the fixed list `[8, 43, 54, 61]` from `B`. -/
def ts5 : List Test := [
  .cut 40,
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .cut 19,
  .close (.done ⟨[(6,6),(2,6),(4,6),(2,4),(5,6),(2,5)],
      [(6,6),(0,1),(2,6),(0,3),(1,3),(4,6),(2,4),(3,4),(0,5),(1,5),(2,5)],
      [(0,6),(0,1),(3,6),(1,3),(5,6),(1,5)]⟩),
  .cut 19,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .close (.done ⟨[(6,6),(0,1),(2,6),(0,3),(1,3),(4,6),(2,4),(3,4),(0,5),(1,5),(2,5)],
      [(6,6),(2,6),(3,6),(4,6),(2,4),(3,4)],[(0,6),(0,1),(3,6),(1,3),(5,6),(1,5)]⟩),
  .cut 46,
  .cut 46,
  .cut 19,
  .close (.done ⟨[(3,6),(2,3),(4,6),(2,4),(5,6),(2,5)],[],[]⟩),
  .cut 19,
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .close (.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩),
  .cut 19,
  .cut 58,
  .cut 19,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .cut 7,
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .close (.done ⟨[],[(6,6),(0,6),(1,6),(0,1)],[]⟩),
  .close (.done ⟨[(3,6),(4,6),(3,5),(4,5)],[(2,6),(2,3),(5,6),(3,5)],[]⟩),
  .cut 19,
  .cut 44,
  .cut 19]
theorem check5 : sweep 1 (combine A [[8,43,54,61]] C D) ts5 = true := by decide +kernel
theorem ok5 : Safe 1 A [[8,43,54,61]] C D := sweep_sound check5
/-- The 36 tests in `C` then `D` order for the fixed list `[8, 43, 55, 60]` from `B`. -/
def ts6 : List Test := [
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
theorem check6 : sweep 1 (combine A [[8,43,55,60]] C D) ts6 = true := by decide +kernel
theorem ok6 : Safe 1 A [[8,43,55,60]] C D := sweep_sound check6
theorem all_ok : Safe 1 A B C D :=
  safe_append ok0
    (safe_append ok1
      (safe_append ok2
        (safe_append ok3
          (safe_append ok4
            (safe_append ok5 (ok6))))))
theorem closed : chartScope 1 [0,23,28,35] ([2,10,13,15],[1,3,5,15],[2,4,6,8]) := by
  apply safe_chart (by decide) (by decide)
  change Safe 1 A (pool 0 [2,10,13,15]) (pool 1 [1,3,5,15]) (pool 2 [2,4,6,8])
  rw [B_ok,C_ok,D_ok]
  exact all_ok
end cell3

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
