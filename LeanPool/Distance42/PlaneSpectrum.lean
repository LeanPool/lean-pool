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

public import LeanPool.Distance42.PlaneSharp
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

/-! The complete spectrum. Every entry is checked from the column bits. -/
@[expose] public section
namespace FlatPlane
open FlatOrth

-- Plane [1, 3, 5, 7], projection masks [1, 8, 16, 32, 64, 128].
/-- The projection for the example with 2 extensions. -/
private def p2 : W →ₗ[ZMod 2] Q :=
  LinearMap.pi (fun j => eval8 ((![![1,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0], ![0,0,0,0,1,0,0,0], ![0,0,0,0,0,1,0,0],
    ![0,0,0,0,0,0,1,0], ![0,0,0,0,0,0,0,1]] : Fin 6 → W) j))

/-- A right inverse to the projection for the example with 2 extensions. -/
private def lift2 (x : Q) : W := ![x 0, 0, 0, x 1, x 2, x 3, x 4, x 5]

private theorem right2 : ∀ y, p2 (lift2 y) = y := by decide +kernel

/-- The list of quotient labels for the example with 2 extensions. -/
private def image2 : Fin 48 → Q :=
  ![![1,0,0,0,0,0], ![1,0,0,0,0,0], ![0,0,0,0,0,0], ![0,0,0,0,0,0],
    ![1,0,0,0,0,0], ![1,0,0,0,0,0], ![1,0,0,0,0,0], ![1,0,0,0,0,0],
    ![1,1,0,0,0,0], ![1,0,1,0,0,0], ![0,1,1,0,0,0], ![1,0,0,1,0,0],
    ![0,1,0,1,0,0], ![0,0,1,1,0,0], ![0,1,1,1,0,0], ![0,1,1,1,0,0],
    ![1,0,0,0,1,0], ![0,1,0,0,1,0], ![0,0,1,0,1,0], ![1,1,1,0,1,0],
    ![0,1,1,0,1,0], ![0,0,0,1,1,0], ![1,1,0,1,1,0], ![0,1,0,1,1,0],
    ![0,0,1,1,1,0], ![1,0,1,1,1,0], ![0,1,1,1,1,0], ![1,1,1,1,1,0],
    ![1,1,0,0,0,1], ![1,0,1,0,0,1], ![1,1,1,0,0,1], ![1,0,0,1,0,1],
    ![1,1,0,1,0,1], ![1,0,1,1,0,1], ![1,1,1,1,0,1], ![0,1,1,1,0,1],
    ![0,0,0,0,1,1], ![1,1,0,0,1,1], ![1,0,1,0,1,1], ![0,1,1,0,1,1],
    ![1,1,1,0,1,1], ![1,0,0,1,1,1], ![1,1,0,1,1,1], ![0,1,0,1,1,1],
    ![1,0,1,1,1,1], ![0,0,1,1,1,1], ![0,1,1,1,1,1], ![1,1,1,1,1,1]]

private theorem projects2 : ∀ j, p2 (columns j) = image2 j := by decide +kernel

theorem plane2 : HasPlane columns 2 := by
  refine ⟨p2, fun y => ⟨lift2 y, right2 y⟩, ?_⟩
  rw [show p2 ∘ columns = image2 from funext projects2]
  exact ⟨![1,0,0,0,0,0], by decide +kernel, by decide +kernel⟩

-- Plane [2, 7, 91, 94], projection masks [2, 13, 21, 32, 69, 128].
/-- The projection for the example with 3 extensions. -/
private def p3 : W →ₗ[ZMod 2] Q :=
  LinearMap.pi (fun j => eval8 ((![![0,1,0,0,0,0,0,0],
    ![1,0,1,1,0,0,0,0], ![1,0,1,0,1,0,0,0], ![0,0,0,0,0,1,0,0],
    ![1,0,1,0,0,0,1,0], ![0,0,0,0,0,0,0,1]] : Fin 6 → W) j))

/-- A right inverse to the projection for the example with 3 extensions. -/
private def lift3 (x : Q) : W := ![x 4, x 0, 0, x 1 + x 4, x 2 + x 4, x 3, 0, x 5]

private theorem right3 : ∀ y, p3 (lift3 y) = y := by decide +kernel

/-- The list of quotient labels for the example with 3 extensions. -/
private def image3 : Fin 48 → Q :=
  ![![1,1,1,0,1,0], ![1,1,1,0,1,0], ![1,0,0,0,0,0], ![1,0,0,0,0,0],
    ![0,1,1,0,1,0], ![0,1,1,0,1,0], ![1,0,0,0,0,0], ![1,0,0,0,0,0],
    ![1,0,1,0,1,0], ![1,1,0,0,1,0], ![0,1,1,0,0,0], ![1,1,1,1,1,0],
    ![1,1,0,1,0,0], ![0,1,0,1,1,0], ![1,1,1,1,0,0], ![1,0,0,1,1,0],
    ![1,1,1,0,0,0], ![0,1,0,0,1,0], ![0,1,0,0,0,0], ![1,0,0,0,0,0],
    ![1,0,0,0,0,0], ![0,1,1,1,0,0], ![1,1,0,1,1,0], ![0,0,1,1,0,0],
    ![1,0,1,1,1,0], ![0,1,0,1,0,0], ![1,1,1,1,1,0], ![0,1,1,1,1,0],
    ![1,0,1,0,1,1], ![1,0,1,0,0,1], ![1,0,0,0,1,1], ![0,0,0,1,0,1],
    ![1,0,1,1,1,1], ![0,1,0,1,1,1], ![0,1,1,1,0,1], ![0,0,0,1,1,1],
    ![1,1,1,0,0,1], ![0,0,1,0,0,1], ![0,0,1,0,1,1], ![1,1,1,0,1,1],
    ![0,1,1,0,1,1], ![1,1,1,1,0,1], ![0,0,1,1,0,1], ![1,0,1,1,0,1],
    ![0,1,0,1,0,1], ![1,1,0,1,0,1], ![0,1,1,1,1,1], ![1,1,1,1,1,1]]

private theorem projects3 : ∀ j, p3 (columns j) = image3 j := by decide +kernel

theorem plane3 : HasPlane columns 3 := by
  refine ⟨p3, fun y => ⟨lift3 y, right3 y⟩, ?_⟩
  rw [show p3 ∘ columns = image3 from funext projects3]
  exact ⟨![1,0,0,0,0,0], by decide +kernel, by decide +kernel⟩

-- Plane [0, 1, 2, 3], projection masks [4, 8, 16, 32, 64, 128].
/-- The projection for the example with 4 extensions. -/
private def p4 : W →ₗ[ZMod 2] Q :=
  LinearMap.pi (fun j => eval8 ((![![0,0,1,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0], ![0,0,0,0,1,0,0,0], ![0,0,0,0,0,1,0,0],
    ![0,0,0,0,0,0,1,0], ![0,0,0,0,0,0,0,1]] : Fin 6 → W) j))

/-- A right inverse to the projection for the example with 4 extensions. -/
private def lift4 (x : Q) : W := ![0, 0, x 0, x 1, x 2, x 3, x 4, x 5]

private theorem right4 : ∀ y, p4 (lift4 y) = y := by decide +kernel

/-- The list of quotient labels for the example with 4 extensions. -/
private def image4 : Fin 48 → Q :=
  ![![0,0,0,0,0,0], ![0,0,0,0,0,0], ![0,0,0,0,0,0], ![0,0,0,0,0,0],
    ![0,0,0,0,0,0], ![0,0,0,0,0,0], ![1,0,0,0,0,0], ![1,0,0,0,0,0],
    ![0,1,0,0,0,0], ![0,0,1,0,0,0], ![0,1,1,0,0,0], ![0,0,0,1,0,0],
    ![0,1,0,1,0,0], ![1,0,1,1,0,0], ![0,1,1,1,0,0], ![1,1,1,1,0,0],
    ![0,0,0,0,1,0], ![0,1,0,0,1,0], ![1,0,1,0,1,0], ![0,1,1,0,1,0],
    ![1,1,1,0,1,0], ![1,0,0,1,1,0], ![1,1,0,1,1,0], ![1,1,0,1,1,0],
    ![0,0,1,1,1,0], ![0,0,1,1,1,0], ![0,1,1,1,1,0], ![1,1,1,1,1,0],
    ![0,1,0,0,0,1], ![1,0,1,0,0,1], ![0,1,1,0,0,1], ![1,0,0,1,0,1],
    ![0,1,0,1,0,1], ![0,0,1,1,0,1], ![1,1,1,1,0,1], ![1,1,1,1,0,1],
    ![1,0,0,0,1,1], ![0,1,0,0,1,1], ![1,0,1,0,1,1], ![0,1,1,0,1,1],
    ![1,1,1,0,1,1], ![0,0,0,1,1,1], ![0,1,0,1,1,1], ![1,1,0,1,1,1],
    ![0,0,1,1,1,1], ![1,0,1,1,1,1], ![0,1,1,1,1,1], ![1,1,1,1,1,1]]

private theorem projects4 : ∀ j, p4 (columns j) = image4 j := by decide +kernel

theorem plane4 : HasPlane columns 4 := by
  refine ⟨p4, fun y => ⟨lift4 y, right4 y⟩, ?_⟩
  rw [show p4 ∘ columns = image4 from funext projects4]
  exact ⟨![0,0,0,0,0,0], by decide +kernel, by decide +kernel⟩

namespace Extra0
-- Independent lift 14 in the length 21 census order.
/-- The 48 columns of the additional example in this namespace. -/
def columns : Fin 48 → W :=
  ![![1,0,1,0,0,0,0,0], ![0,0,1,0,0,0,0,0], ![1,1,1,0,0,0,0,0], ![0,1,1,0,0,0,1,0],
    ![1,0,0,1,0,0,0,0], ![0,0,0,1,0,0,1,0], ![1,1,0,1,0,0,0,1], ![0,1,0,1,0,0,1,0],
    ![1,0,1,1,0,0,0,0], ![0,0,1,1,0,0,1,1], ![1,1,1,1,0,0,0,1], ![0,1,1,1,0,0,0,0],
    ![0,1,0,0,1,0,0,0], ![0,0,1,0,1,0,0,0], ![1,1,1,0,1,0,0,0], ![0,1,1,0,1,0,1,0],
    ![0,0,0,1,1,0,1,1], ![1,1,0,1,1,0,1,0], ![0,1,0,1,1,0,1,1], ![1,0,1,1,1,0,1,0],
    ![0,0,1,1,1,0,1,1], ![1,1,1,1,1,0,1,0], ![0,0,0,0,0,1,0,0], ![0,1,0,0,0,1,1,0],
    ![0,0,1,0,0,1,0,0], ![1,1,1,0,0,1,0,0], ![1,1,0,1,0,1,0,0], ![0,1,0,1,0,1,1,1],
    ![1,0,1,1,0,1,0,1], ![0,0,1,1,0,1,0,0], ![1,1,1,1,0,1,1,1], ![0,1,1,1,0,1,0,0],
    ![0,0,0,0,1,1,1,0], ![1,1,0,0,1,1,0,1], ![0,1,0,0,1,1,0,1], ![1,0,1,0,1,1,0,1],
    ![0,0,1,0,1,1,1,1], ![0,1,1,0,1,1,0,0], ![0,0,0,1,1,1,0,0], ![1,1,0,1,1,1,1,1],
    ![0,1,0,1,1,1,0,1], ![1,1,1,1,1,1,0,1], ![1,0,0,0,0,0,0,0], ![1,0,0,0,0,0,1,0],
    ![1,0,0,0,0,0,0,1], ![1,0,0,0,0,0,0,1], ![1,0,0,0,0,0,1,1], ![1,0,0,0,0,0,1,1]]

theorem support : ∀ j, columns j ≠ 0 := by decide +kernel

-- Plane [1, 65, 129, 193], projection masks [1, 2, 4, 8, 16, 32].
/-- The projection for the example with 0 extensions. -/
private def p0 : W →ₗ[ZMod 2] Q :=
  LinearMap.pi (fun j => eval8 ((![![1,0,0,0,0,0,0,0],
    ![0,1,0,0,0,0,0,0], ![0,0,1,0,0,0,0,0], ![0,0,0,1,0,0,0,0],
    ![0,0,0,0,1,0,0,0], ![0,0,0,0,0,1,0,0]] : Fin 6 → W) j))

/-- A right inverse to the projection for the example with 0 extensions. -/
private def lift0 (x : Q) : W := ![x 0, x 1, x 2, x 3, x 4, x 5, 0, 0]

private theorem right0 : ∀ y, p0 (lift0 y) = y := by decide +kernel

/-- The list of quotient labels for the example with 0 extensions. -/
private def image0 : Fin 48 → Q :=
  ![![1,0,1,0,0,0], ![0,0,1,0,0,0], ![1,1,1,0,0,0], ![0,1,1,0,0,0],
    ![1,0,0,1,0,0], ![0,0,0,1,0,0], ![1,1,0,1,0,0], ![0,1,0,1,0,0],
    ![1,0,1,1,0,0], ![0,0,1,1,0,0], ![1,1,1,1,0,0], ![0,1,1,1,0,0],
    ![0,1,0,0,1,0], ![0,0,1,0,1,0], ![1,1,1,0,1,0], ![0,1,1,0,1,0],
    ![0,0,0,1,1,0], ![1,1,0,1,1,0], ![0,1,0,1,1,0], ![1,0,1,1,1,0],
    ![0,0,1,1,1,0], ![1,1,1,1,1,0], ![0,0,0,0,0,1], ![0,1,0,0,0,1],
    ![0,0,1,0,0,1], ![1,1,1,0,0,1], ![1,1,0,1,0,1], ![0,1,0,1,0,1],
    ![1,0,1,1,0,1], ![0,0,1,1,0,1], ![1,1,1,1,0,1], ![0,1,1,1,0,1],
    ![0,0,0,0,1,1], ![1,1,0,0,1,1], ![0,1,0,0,1,1], ![1,0,1,0,1,1],
    ![0,0,1,0,1,1], ![0,1,1,0,1,1], ![0,0,0,1,1,1], ![1,1,0,1,1,1],
    ![0,1,0,1,1,1], ![1,1,1,1,1,1], ![1,0,0,0,0,0], ![1,0,0,0,0,0],
    ![1,0,0,0,0,0], ![1,0,0,0,0,0], ![1,0,0,0,0,0], ![1,0,0,0,0,0]]

private theorem projects0 : ∀ j, p0 (columns j) = image0 j := by decide +kernel

theorem plane0 : HasPlane columns 0 := by
  refine ⟨p0, fun y => ⟨lift0 y, right0 y⟩, ?_⟩
  rw [show p0 ∘ columns = image0 from funext projects0]
  exact ⟨![1,0,0,0,0,0], by decide +kernel, by decide +kernel⟩

/-- Prepend two digits to a six-bit vector. -/
private def pack (a b : ZMod 2) (y : Q) : W :=
  ![a,b,y 0,y 1,y 2,y 3,y 4,y 5]

/-- A nonzero message has weight 20, 24 or 28 for the displayed columns. -/
private def Good (x : W) : Prop :=
  x ≠ 0 → wt (fun j => eval8 (columns j)) x = 20 ∨
    wt (fun j => eval8 (columns j)) x = 24 ∨ wt (fun j => eval8 (columns j)) x = 28

private theorem slice00 : ∀ y, Good (pack 0 0 y) := by unfold Good; decide +kernel
private theorem slice01 : ∀ y, Good (pack 0 1 y) := by unfold Good; decide +kernel
private theorem slice10 : ∀ y, Good (pack 1 0 y) := by unfold Good; decide +kernel
private theorem slice11 : ∀ y, Good (pack 1 1 y) := by unfold Good; decide +kernel

theorem weights : ∀ x : W, x ≠ 0 →
    wt (fun j => eval8 (columns j)) x = 20 ∨
    wt (fun j => eval8 (columns j)) x = 24 ∨
    wt (fun j => eval8 (columns j)) x = 28 := by
  intro x
  change Good x
  let y : Q := ![x 2,x 3,x 4,x 5,x 6,x 7]
  have eq : x = pack (x 0) (x 1) y := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  have bin : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases bin (x 0) with h0 | h0 <;> rcases bin (x 1) with h1 | h1 <;> rw [h0,h1]
  · exact slice00 y
  · exact slice01 y
  · exact slice10 y
  · exact slice11 y

end Extra0

namespace Extra1
-- Independent lift 12 in the length 21 census order.
/-- The 48 columns of the additional example in this namespace. -/
def columns : Fin 48 → W :=
  ![![0,0,1,0,0,0,0,0], ![1,1,1,0,0,0,0,0], ![0,1,1,0,0,0,0,0], ![1,0,0,1,0,0,0,0],
    ![0,0,0,1,0,0,0,1], ![1,1,0,1,0,0,1,1], ![0,1,0,1,0,0,0,1], ![1,0,1,1,0,0,0,0],
    ![0,0,1,1,0,0,0,1], ![1,1,1,1,0,0,0,0], ![0,1,1,1,0,0,0,0], ![0,1,1,1,0,0,1,0],
    ![0,0,0,0,1,0,0,0], ![0,1,0,0,1,0,1,1], ![0,0,1,0,1,0,1,1], ![1,1,1,0,1,0,0,0],
    ![0,1,1,0,1,0,0,1], ![1,1,0,1,1,0,1,0], ![0,1,0,1,1,0,1,1], ![0,0,1,1,1,0,1,0],
    ![1,1,1,1,1,0,0,1], ![0,1,1,1,1,0,1,0], ![0,0,0,0,0,1,0,0], ![0,1,0,0,0,1,1,1],
    ![1,0,1,0,0,1,0,0], ![0,0,1,0,0,1,1,0], ![0,1,1,0,0,1,0,1], ![0,0,0,1,0,1,1,0],
    ![1,1,0,1,0,1,0,0], ![0,0,1,1,0,1,1,1], ![1,1,1,1,0,1,1,0], ![0,1,1,1,0,1,1,0],
    ![0,0,0,0,1,1,1,1], ![0,1,0,0,1,1,0,1], ![0,0,1,0,1,1,1,0], ![1,1,1,0,1,1,0,1],
    ![0,1,1,0,1,1,0,1], ![1,0,0,1,1,1,1,0], ![0,0,0,1,1,1,1,0], ![1,1,0,1,1,1,0,0],
    ![0,1,0,1,1,1,1,1], ![0,0,1,1,1,1,1,0], ![1,0,0,0,0,0,0,0], ![1,0,0,0,0,0,1,0],
    ![1,0,0,0,0,0,1,0], ![1,0,0,0,0,0,0,1], ![1,0,0,0,0,0,1,1], ![1,0,0,0,0,0,1,1]]

theorem support : ∀ j, columns j ≠ 0 := by decide +kernel

-- Plane [1, 65, 129, 193], projection masks [1, 2, 4, 8, 16, 32].
/-- The projection for the example with 1 extension. -/
private def p1 : W →ₗ[ZMod 2] Q :=
  LinearMap.pi (fun j => eval8 ((![![1,0,0,0,0,0,0,0],
    ![0,1,0,0,0,0,0,0], ![0,0,1,0,0,0,0,0], ![0,0,0,1,0,0,0,0],
    ![0,0,0,0,1,0,0,0], ![0,0,0,0,0,1,0,0]] : Fin 6 → W) j))

/-- A right inverse to the projection for the example with 1 extension. -/
private def lift1 (x : Q) : W := ![x 0, x 1, x 2, x 3, x 4, x 5, 0, 0]

private theorem right1 : ∀ y, p1 (lift1 y) = y := by decide +kernel

/-- The list of quotient labels for the example with 1 extension. -/
private def image1 : Fin 48 → Q :=
  ![![0,0,1,0,0,0], ![1,1,1,0,0,0], ![0,1,1,0,0,0], ![1,0,0,1,0,0],
    ![0,0,0,1,0,0], ![1,1,0,1,0,0], ![0,1,0,1,0,0], ![1,0,1,1,0,0],
    ![0,0,1,1,0,0], ![1,1,1,1,0,0], ![0,1,1,1,0,0], ![0,1,1,1,0,0],
    ![0,0,0,0,1,0], ![0,1,0,0,1,0], ![0,0,1,0,1,0], ![1,1,1,0,1,0],
    ![0,1,1,0,1,0], ![1,1,0,1,1,0], ![0,1,0,1,1,0], ![0,0,1,1,1,0],
    ![1,1,1,1,1,0], ![0,1,1,1,1,0], ![0,0,0,0,0,1], ![0,1,0,0,0,1],
    ![1,0,1,0,0,1], ![0,0,1,0,0,1], ![0,1,1,0,0,1], ![0,0,0,1,0,1],
    ![1,1,0,1,0,1], ![0,0,1,1,0,1], ![1,1,1,1,0,1], ![0,1,1,1,0,1],
    ![0,0,0,0,1,1], ![0,1,0,0,1,1], ![0,0,1,0,1,1], ![1,1,1,0,1,1],
    ![0,1,1,0,1,1], ![1,0,0,1,1,1], ![0,0,0,1,1,1], ![1,1,0,1,1,1],
    ![0,1,0,1,1,1], ![0,0,1,1,1,1], ![1,0,0,0,0,0], ![1,0,0,0,0,0],
    ![1,0,0,0,0,0], ![1,0,0,0,0,0], ![1,0,0,0,0,0], ![1,0,0,0,0,0]]

private theorem projects1 : ∀ j, p1 (columns j) = image1 j := by decide +kernel

theorem plane1 : HasPlane columns 1 := by
  refine ⟨p1, fun y => ⟨lift1 y, right1 y⟩, ?_⟩
  rw [show p1 ∘ columns = image1 from funext projects1]
  exact ⟨![1,0,0,0,0,0], by decide +kernel, by decide +kernel⟩

/-- Prepend two digits to a six-bit vector. -/
private def pack (a b : ZMod 2) (y : Q) : W :=
  ![a,b,y 0,y 1,y 2,y 3,y 4,y 5]

/-- A nonzero message has weight 20, 24 or 28 for the displayed columns. -/
private def Good (x : W) : Prop :=
  x ≠ 0 → wt (fun j => eval8 (columns j)) x = 20 ∨
    wt (fun j => eval8 (columns j)) x = 24 ∨ wt (fun j => eval8 (columns j)) x = 28

private theorem slice00 : ∀ y, Good (pack 0 0 y) := by unfold Good; decide +kernel
private theorem slice01 : ∀ y, Good (pack 0 1 y) := by unfold Good; decide +kernel
private theorem slice10 : ∀ y, Good (pack 1 0 y) := by unfold Good; decide +kernel
private theorem slice11 : ∀ y, Good (pack 1 1 y) := by unfold Good; decide +kernel

theorem weights : ∀ x : W, x ≠ 0 →
    wt (fun j => eval8 (columns j)) x = 20 ∨
    wt (fun j => eval8 (columns j)) x = 24 ∨
    wt (fun j => eval8 (columns j)) x = 28 := by
  intro x
  change Good x
  let y : Q := ![x 2,x 3,x 4,x 5,x 6,x 7]
  have eq : x = pack (x 0) (x 1) y := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  have bin : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases bin (x 0) with h0 | h0 <;> rcases bin (x 1) with h1 | h1 <;> rw [h0,h1]
  · exact slice00 y
  · exact slice01 y
  · exact slice10 y
  · exact slice11 y

end Extra1

theorem spectrum (t : ℕ) :
    (∃ c : Fin 48 → W, (∀ j, c j ≠ 0) ∧
      (∀ x : W, x ≠ 0 → wt (fun j => eval8 (c j)) x = 20 ∨
        wt (fun j => eval8 (c j)) x = 24 ∨ wt (fun j => eval8 (c j)) x = 28) ∧
      HasPlane c t) ↔ t ≤ 5 ∨ t = 7 := by
  constructor
  · rintro ⟨c, _, hw, ht⟩
    exact gap c hw t ht
  · intro h
    obtain ⟨c, hs, hw, h7, h5⟩ := both
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 7 by omega)
      with e|e|e|e|e|e|e <;> subst t
    · exact ⟨Extra0.columns, Extra0.support, Extra0.weights, Extra0.plane0⟩
    · exact ⟨Extra1.columns, Extra1.support, Extra1.weights, Extra1.plane1⟩
    · exact ⟨columns, support, weights, plane2⟩
    · exact ⟨columns, support, weights, plane3⟩
    · exact ⟨columns, support, weights, plane4⟩
    · exact ⟨c, hs, hw, h5⟩
    · exact ⟨c, hs, hw, h7⟩

end FlatPlane
