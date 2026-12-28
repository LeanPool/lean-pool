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

/-- The empty catalogue for four-point origin lists with first positive value 1. -/
def anchorList1 : List (List ℕ) := []
theorem at_1_exact : anchorsAt 1 = anchorList1 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 2. -/
def anchorList2 : List (List ℕ) := []
theorem at_2_exact : anchorsAt 2 = anchorList2 := by decide +kernel
/-- The 12 four-point origin lists with first positive value 3 in the catalogue. -/
def anchorList3 : List (List ℕ) :=
  [[0,3,5,6],[0,3,5,9],[0,3,6,17],[0,3,9,17],[0,3,12,15],[0,3,12,17],
    [0,3,15,48],[0,3,20,23],[0,3,21,22],[0,3,24,27],[0,3,26,37],[0,3,30,33]]
theorem at_3_exact : anchorsAt 3 = anchorList3 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 4. -/
def anchorList4 : List (List ℕ) := []
theorem at_4_exact : anchorsAt 4 = anchorList4 := by decide +kernel
/-- The 3 four-point origin lists with first positive value 5 in the catalogue. -/
def anchorList5 : List (List ℕ) := [[0,5,6,9],[0,5,9,18],[0,5,12,18]]
theorem at_5_exact : anchorsAt 5 = anchorList5 := by decide +kernel
/-- The 10 four-point origin lists with first positive value 6 in the catalogue. -/
def anchorList6 : List (List ℕ) := [[0,6,9,15],[0,6,9,17],[0,6,11,13],[0,6,12,17],[0,6,17,23],
    [0,6,18,20],[0,6,27,29],[0,6,27,33],[0,6,28,35],[0,6,30,33]]
theorem at_6_exact : anchorsAt 6 = anchorList6 := by decide +kernel
/-- The 5 four-point origin lists with first positive value 7 in the catalogue. -/
def anchorList7 : List (List ℕ) := [[0,7,11,12],[0,7,11,18],[0,7,14,18],[0,7,18,21],[0,7,26,33]]
theorem at_7_exact : anchorsAt 7 = anchorList7 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 8. -/
def anchorList8 : List (List ℕ) := []
theorem at_8_exact : anchorsAt 8 = anchorList8 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor
