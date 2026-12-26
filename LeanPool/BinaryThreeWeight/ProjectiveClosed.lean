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

public import LeanPool.BinaryThreeWeight.SliceRank
public import LeanPool.BinaryThreeWeight.PlaneClosed

/-! Only normalization for genuine spectra is needed by the code problem. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted

theorem spectrum_covered : SpectrumCover := by
  intro g s
  obtain ⟨u,ne,b,r⟩ := rank_two_exists g s.pm s.cubic s.total
  obtain ⟨e,eq⟩ := s.plane_normal (u := u) ⟨ne,b,r⟩
  exact ⟨0,e,0,fun x => by rw [add_zero]; exact eq x⟩

theorem no_finite_instance : ¬ FiniteInstance := by
  rw [finite_iff_spectrum_model spectrum_covered]
  exact no_columns

theorem projective_eight :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 := maximum_iff.mpr no_finite_instance

end LeanPool.BinaryThreeWeight.Unrestricted
