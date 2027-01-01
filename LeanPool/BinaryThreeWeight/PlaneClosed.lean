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

public import LeanPool.BinaryThreeWeight.ModelBasis
public import LeanPool.BinaryThreeWeight.ShapeRoute

/-! Any genuine lift must avoid positive correlations of 256.
Only the case with many rank-four directions remains in the exact bounds. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Eight

theorem Spectrum.plane_normal {g : V → ℤ} (s : Spectrum g) {u : V}
    (m : Marked g u 128) : ∃ e : Change, ∀ x, g (e x) = model x := by
  obtain ⟨a,b,p⟩ := s.rank_two_plane m
  obtain ⟨l,x,d⟩ := s.marked_slice m p
  exact ((get_frame s p d).canonical s p).equivalent canonical_model

theorem classify_shape : ClassifyShape := by
  intro g A s h u a b l x m _ _ _ _
  obtain ⟨e,t⟩ := s.plane_normal m
  exact ⟨0,e,0,fun x => by rw [add_zero]; exact t x⟩

theorem Lift.many {g : V → ℤ} {A : Generator} (h : Lift g A) (s : Spectrum g) :
    ManyFour g := by
  have small : ∀ u, ¬Marked g u 128 := by
    intro u m
    obtain ⟨e,t⟩ := s.plane_normal m
    exact no_columns ⟨_,h.change e t⟩
  exact ⟨small,s.ten small⟩

theorem nine_of_four (hf : ClassifyFour) :
    ¬∃ C : Code, Module.finrank (ZMod 2) C = 9 ∧ Projective C ∧ AllowedWeights C :=
  nine_reduced classify_shape hf

theorem maximum_of_four (hf : ClassifyFour) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  maximum_reduced classify_shape hf

theorem three_of_four (hf : ClassifyFour) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  three_reduced classify_shape hf

end LeanPool.BinaryThreeWeight.Unrestricted
