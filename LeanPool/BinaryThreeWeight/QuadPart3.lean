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

/-- The empty catalogue for four-point origin lists with first positive value 25. -/
def anchorList25 : List (List ℕ) := []
theorem at_25_exact : anchorsAt 25 = anchorList25 := by decide +kernel
/-- The 2 four-point origin lists with first positive value 26 in the catalogue. -/
def anchorList26 : List (List ℕ) := [[0,26,37,63],[0,26,47,53]]
theorem at_26_exact : anchorsAt 26 = anchorList26 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 27. -/
def anchorList27 : List (List ℕ) := []
theorem at_27_exact : anchorsAt 27 = anchorList27 := by decide +kernel
/-- The 4 four-point origin lists with first positive value 28 in the catalogue. -/
def anchorList28 : List (List ℕ) := [[0,28,31,33],[0,28,31,43],[0,28,35,48],[0,28,35,63]]
theorem at_28_exact : anchorsAt 28 = anchorList28 := by decide +kernel
/-- The 5 four-point origin lists with first positive value 29 in the catalogue. -/
def anchorList29 : List (List ℕ) :=
  [[0,29,30,33],[0,29,30,43],[0,29,34,63],[0,29,38,42],[0,29,46,51]]
theorem at_29_exact : anchorsAt 29 = anchorList29 := by decide +kernel
/-- The 2 four-point origin lists with first positive value 30 in the catalogue. -/
def anchorList30 : List (List ℕ) := [[0,30,33,63],[0,30,43,53]]
theorem at_30_exact : anchorsAt 30 = anchorList30 := by decide +kernel
/-- The 4 four-point origin lists with first positive value 31 in the catalogue. -/
def anchorList31 : List (List ℕ) := [[0,31,33,42],[0,31,42,53],[0,31,46,49],[0,31,47,48]]
theorem at_31_exact : anchorsAt 31 = anchorList31 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 32. -/
def anchorList32 : List (List ℕ) := []
theorem at_32_exact : anchorsAt 32 = anchorList32 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor
