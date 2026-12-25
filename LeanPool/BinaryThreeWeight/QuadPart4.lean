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

/-- The empty catalogue for four-point origin lists with first positive value 33. -/
def anchorList33 : List (List ℕ) := []
theorem at_33_exact : anchorsAt 33 = anchorList33 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 34. -/
def anchorList34 : List (List ℕ) := []
theorem at_34_exact : anchorsAt 34 = anchorList34 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 35. -/
def anchorList35 : List (List ℕ) := []
theorem at_35_exact : anchorsAt 35 = anchorList35 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 36. -/
def anchorList36 : List (List ℕ) := []
theorem at_36_exact : anchorsAt 36 = anchorList36 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 37. -/
def anchorList37 : List (List ℕ) := []
theorem at_37_exact : anchorsAt 37 = anchorList37 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 38. -/
def anchorList38 : List (List ℕ) := []
theorem at_38_exact : anchorsAt 38 = anchorList38 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 39. -/
def anchorList39 : List (List ℕ) := []
theorem at_39_exact : anchorsAt 39 = anchorList39 := by decide +kernel
/-- The empty catalogue for four-point origin lists with first positive value 40. -/
def anchorList40 : List (List ℕ) := []
theorem at_40_exact : anchorsAt 40 = anchorList40 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor
