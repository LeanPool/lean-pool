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

/-- The empty catalogue for four-point origin lists with first positive value 49. -/
def anchorList49 : List (List ℕ) := []
theorem at_49_exact : anchorsAt 49 = anchorList49 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 50. -/
def anchorList50 : List (List ℕ) := []
theorem at_50_exact : anchorsAt 50 = anchorList50 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 51. -/
def anchorList51 : List (List ℕ) := []
theorem at_51_exact : anchorsAt 51 = anchorList51 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 52. -/
def anchorList52 : List (List ℕ) := []
theorem at_52_exact : anchorsAt 52 = anchorList52 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 53. -/
def anchorList53 : List (List ℕ) := []
theorem at_53_exact : anchorsAt 53 = anchorList53 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 54. -/
def anchorList54 : List (List ℕ) := []
theorem at_54_exact : anchorsAt 54 = anchorList54 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 55. -/
def anchorList55 : List (List ℕ) := []
theorem at_55_exact : anchorsAt 55 = anchorList55 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 56. -/
def anchorList56 : List (List ℕ) := []
theorem at_56_exact : anchorsAt 56 = anchorList56 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor
