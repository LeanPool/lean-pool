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

/-- The empty catalogue for four-point origin lists with first positive value 57. -/
def anchorList57 : List (List ℕ) := []
theorem at_57_exact : anchorsAt 57 = anchorList57 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 58. -/
def anchorList58 : List (List ℕ) := []
theorem at_58_exact : anchorsAt 58 = anchorList58 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 59. -/
def anchorList59 : List (List ℕ) := []
theorem at_59_exact : anchorsAt 59 = anchorList59 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 60. -/
def anchorList60 : List (List ℕ) := []
theorem at_60_exact : anchorsAt 60 = anchorList60 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 61. -/
def anchorList61 : List (List ℕ) := []
theorem at_61_exact : anchorsAt 61 = anchorList61 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 62. -/
def anchorList62 : List (List ℕ) := []
theorem at_62_exact : anchorsAt 62 = anchorList62 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 63. -/
def anchorList63 : List (List ℕ) := []
theorem at_63_exact : anchorsAt 63 = anchorList63 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor
