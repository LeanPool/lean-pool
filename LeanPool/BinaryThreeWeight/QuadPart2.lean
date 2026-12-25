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

/-- The empty catalogue for four-point origin lists with first positive value 17. -/
def anchorList17 : List (List ℕ) := []
theorem at_17_exact : anchorsAt 17 = anchorList17 := by decide +kernel
/-- The 5 four-point origin lists with first positive value 18 in the catalogue. -/
def anchorList18 : List (List ℕ) :=
  [[0,18,28,35],[0,18,29,34],[0,18,29,39],[0,18,30,33],[0,18,31,37]]
theorem at_18_exact : anchorsAt 18 = anchorList18 := by decide +kernel
/-- The 3 four-point origin lists with first positive value 19 in the catalogue. -/
def anchorList19 : List (List ℕ) := [[0,19,29,35],[0,19,29,38],[0,19,31,33]]
theorem at_19_exact : anchorsAt 19 = anchorList19 := by decide +kernel
/-- The unique four-point origin list with first positive value 20 in the catalogue. -/
def anchorList20 : List (List ℕ) := [[0,20,23,43]]
theorem at_20_exact : anchorsAt 20 = anchorList20 := by decide +kernel
/-- The unique four-point origin list with first positive value 21 in the catalogue. -/
def anchorList21 : List (List ℕ) := [[0,21,42,63]]
theorem at_21_exact : anchorsAt 21 = anchorList21 := by decide +kernel
/-- The 3 four-point origin lists with first positive value 22 in the catalogue. -/
def anchorList22 : List (List ℕ) := [[0,22,26,33],[0,22,29,35],[0,22,31,33]]
theorem at_22_exact : anchorsAt 22 = anchorList22 := by decide +kernel
/-- The 6 four-point origin lists with first positive value 23 in the catalogue. -/
def anchorList23 : List (List ℕ) :=
  [[0,23,26,37],[0,23,27,33],[0,23,27,43],[0,23,28,35],[0,23,29,34],
    [0,23,30,33]]
theorem at_23_exact : anchorsAt 23 = anchorList23 := by decide +kernel
/-- The 2 four-point origin lists with first positive value 24 in the catalogue. -/
def anchorList24 : List (List ℕ) := [[0,24,29,39],[0,24,47,55]]
theorem at_24_exact : anchorsAt 24 = anchorList24 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor
