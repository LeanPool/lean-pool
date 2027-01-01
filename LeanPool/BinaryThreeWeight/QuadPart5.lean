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

/-- The empty catalogue for four-point origin lists with first positive value 41. -/
def anchorList41 : List (List ℕ) := []
theorem at_41_exact : anchorsAt 41 = anchorList41 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 42. -/
def anchorList42 : List (List ℕ) := []
theorem at_42_exact : anchorsAt 42 = anchorList42 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 43. -/
def anchorList43 : List (List ℕ) := []
theorem at_43_exact : anchorsAt 43 = anchorList43 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 44. -/
def anchorList44 : List (List ℕ) := []
theorem at_44_exact : anchorsAt 44 = anchorList44 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 45. -/
def anchorList45 : List (List ℕ) := []
theorem at_45_exact : anchorsAt 45 = anchorList45 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 46. -/
def anchorList46 : List (List ℕ) := []
theorem at_46_exact : anchorsAt 46 = anchorList46 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 47. -/
def anchorList47 : List (List ℕ) := []
theorem at_47_exact : anchorsAt 47 = anchorList47 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 48. -/
def anchorList48 : List (List ℕ) := []
theorem at_48_exact : anchorsAt 48 = anchorList48 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor
