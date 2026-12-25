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

public import LeanPool.BinaryThreeWeight.Columns
public import LeanPool.BinaryThreeWeight.FrequencyCut

/-! Each remaining classification premise concerns actual generators only. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted

theorem finite_exclusion (hp : ClassifyPlane) (hf : ClassifyFour) : ¬FiniteInstance := by
  rintro ⟨g,A,s,h⟩
  obtain ⟨e,k⟩ := s.normalize (reduce_classification hp hf s h)
  exact no_columns ⟨_,h.change e k⟩

theorem nine_of_classes (hp : ClassifyPlane) (hf : ClassifyFour) :
    ¬∃ C : Code, Module.finrank (ZMod 2) C = 9 ∧ Projective C ∧ AllowedWeights C := by
  rw [exists_iff]
  exact finite_exclusion hp hf

theorem maximum_of_classes (hp : ClassifyPlane) (hf : ClassifyFour) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  maximum_iff.mpr (finite_exclusion hp hf)

theorem three_of_classes (hp : ClassifyPlane) (hf : ClassifyFour) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  constructor
  · obtain ⟨d,_,w,_⟩ := Example8.example_spec
    exact ⟨_,Example8.projective,w,Example8.realizes,d⟩
  rintro _ ⟨C,pr,hw,_,rfl⟩
  exact (maximum_of_classes hp hf).2 ⟨C,pr,hw,rfl⟩

end LeanPool.BinaryThreeWeight.Unrestricted
