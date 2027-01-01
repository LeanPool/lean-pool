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

public import LeanPool.BinaryThreeWeight.CloseRoute
public import LeanPool.BinaryThreeWeight.SliceRoute
public import LeanPool.BinaryThreeWeight.SliceShape

/-! The plane branch can now assume an explicit decomposition of one
six-dimensional slice into two punctured affine three-flats. The
two cover statements remain mathematical hypotheses. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted

open scoped Classical in
theorem SliceData.shape {g : V → ℤ} {u x : V} {a b l : Frequency}
    (d : SliceData g u a b l x) : SmallCubic.Shape (Slice.sub a b l x g) :=
  d.2.2.1.shape (SmallCubic.sep_subgroup _)

open scoped Classical in
/-- Coverage for a lifted spectrum whose selected slice has the prescribed product shape. -/
def ClassifyShape : Prop :=
  ∀ (g : V → ℤ) (A : Generator), Spectrum g → Lift g A → ∀ u a b l x,
    Marked g u 128 → PlaneData g u a b → pairs A a + pairs A b + pairs A (a+b) = 1 →
    SliceData g u a b l x → SmallCubic.Shape (Slice.sub a b l x g) → Covered g

theorem ClassifyShape.plane (cover : ClassifyShape) : ClassifyPlane := by
  apply ClassifySlice.plane
  intro g A s h u a b l x m p n d
  exact cover g A s h u a b l x m p n d d.shape

theorem nine_reduced (hp : ClassifyShape) (hf : ClassifyFour) :
    ¬∃ C : Code, Module.finrank (ZMod 2) C = 9 ∧ Projective C ∧ AllowedWeights C :=
  nine_of_classes hp.plane hf

theorem maximum_reduced (hp : ClassifyShape) (hf : ClassifyFour) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  maximum_of_classes hp.plane hf

theorem three_reduced (hp : ClassifyShape) (hf : ClassifyFour) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  three_of_classes hp.plane hf

end LeanPool.BinaryThreeWeight.Unrestricted
