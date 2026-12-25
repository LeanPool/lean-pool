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

public import LeanPool.BinaryThreeWeight.ExcludeTwo
public import LeanPool.BinaryThreeWeight.Cycles

/-! Sharp dimension in the presence of an automorphism with a common
cycle length greater than one on all forty-eight coordinates. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight

theorem upper_with_zero_columns (C : Code) (hw : AllowedWeights C) (h : HasUniformCycles C) :
    Module.finrank (ZMod 2) C ≤ 8 := by
  have b := dimension_le_nine C hw
  by_contra! big
  have dim : Module.finrank (ZMod 2) C = 9 := by omega
  obtain ⟨p,hp,cube,free⟩ := three_cycles_of_nine hw h dim
  exact three_cycles_excluded C dim hw p hp cube free

theorem dimension_at_most_eight (C : Code) (h : SymmetricCode C) :
    Module.finrank (ZMod 2) C ≤ 8 :=
  upper_with_zero_columns C h.2.1 h.2.2

theorem maximum_including_zero_columns :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ HasUniformCycles C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  constructor
  · obtain ⟨C,h,dim⟩ := attained
    exact ⟨C,h.2.1,h.2.2,dim⟩
  rintro _ ⟨C,hw,h,rfl⟩
  exact upper_with_zero_columns C hw h

/-- Both attainment and optimality, with no external certificate hypotheses. -/
theorem maximum_dimension_eight :
    IsGreatest {k : ℕ | ∃ C : Code, SymmetricCode C ∧ Module.finrank (ZMod 2) C = k} 8 := by
  refine ⟨attained, ?_⟩
  rintro _ ⟨C,h,rfl⟩
  exact dimension_at_most_eight C h

end LeanPool.BinaryThreeWeight
