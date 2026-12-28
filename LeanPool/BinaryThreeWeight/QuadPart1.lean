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

public import LeanPool.BinaryThreeWeight.QuadAnchor

/-! Replay the exact four-point catalogue inside the kernel. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor

/-- The 12 four-point origin lists with first positive value 9 in the catalogue. -/
def anchorList9 : List (List ℕ) := [[0,9,10,18],[0,9,10,23],[0,9,12,17],[0,9,14,19],[0,9,15,18],
    [0,9,18,20],[0,9,18,27],[0,9,19,21],[0,9,22,31],[0,9,28,35],[0,9,29,34],[0,9,30,33]]
theorem at_9_exact : anchorsAt 9 = anchorList9 := by decide +kernel
/-- The 4 four-point origin lists with first positive value 10 in the catalogue. -/
def anchorList10 : List (List ℕ) := [[0,10,18,23],[0,10,23,29],[0,10,23,33],[0,10,29,33]]
theorem at_10_exact : anchorsAt 10 = anchorList10 := by decide +kernel
/-- The 6 four-point origin lists with first positive value 11 in the catalogue. -/
def anchorList11 : List (List ℕ) :=
  [[0,11,12,22],[0,11,13,18],[0,11,19,24],[0,11,22,33],[0,11,23,28],
    [0,11,28,33]]
theorem at_11_exact : anchorsAt 11 = anchorList11 := by decide +kernel
/-- The 19 four-point origin lists with first positive value 12 in the catalogue. -/
def anchorList12 : List (List ℕ) :=
  [[0,12,15,18],[0,12,17,18],[0,12,17,23],[0,12,18,27],[0,12,19,21],
    [0,12,19,26],[0,12,19,31],[0,12,19,35],[0,12,21,22],[0,12,22,26],[0,12,22,35],[0,12,23,27],
    [0,12,23,34],[0,12,23,39],[0,12,25,35],[0,12,25,38],[0,12,27,33],[0,12,29,34],[0,12,30,33]]
theorem at_12_exact : anchorsAt 12 = anchorList12 := by decide +kernel
/-- The 6 four-point origin lists with first positive value 13 in the catalogue. -/
def anchorList13 : List (List ℕ) :=
  [[0,13,14,18],[0,13,18,21],[0,13,18,31],[0,13,23,26],[0,13,23,35],
    [0,13,26,33]]
theorem at_13_exact : anchorsAt 13 = anchorList13 := by decide +kernel
/-- The 8 four-point origin lists with first positive value 14 in the catalogue. -/
def anchorList14 : List (List ℕ) :=
  [[0,14,19,24],[0,14,19,33],[0,14,22,24],[0,14,22,33],[0,14,23,25],
    [0,14,23,37],[0,14,25,33],[0,14,28,33]]
theorem at_14_exact : anchorsAt 14 = anchorList14 := by decide +kernel
/-- The 8 four-point origin lists with first positive value 15 in the catalogue. -/
def anchorList15 : List (List ℕ) :=
  [[0,15,18,23],[0,15,18,24],[0,15,18,33],[0,15,23,24],[0,15,23,33],
    [0,15,24,33],[0,15,29,33],[0,15,48,63]]
theorem at_15_exact : anchorsAt 15 = anchorList15 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 16. -/
def anchorList16 : List (List ℕ) := []
theorem at_16_exact : anchorsAt 16 = anchorList16 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor
