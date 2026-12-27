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

public import LeanPool.BinaryThreeWeight.Certificate
import all LeanPool.BinaryThreeWeight.Reduction
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.NormNum

/-! A narrower classification target. The parameters in this file are
mathematical premises. No enumeration result is assumed as an axiom. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

open scoped Classical in
/-- Restrict to the actual sign spectrum, and mark a nonzero derivative
with the small polar codimension obtained from the correlation bound. -/
def Marked (g : V → ℤ) (u : V) (n : ℕ) : Prop :=
  u ≠ 0 ∧ ac g u = (if n = 32 then 128 else 256) ∧
    Fintype.card (rad (diff g u)) = n

namespace Twist

/-- The two-element field used for exponents of signs. -/
abbrev Bit := ZMod 2

/-- An ordered binary coordinate space of dimension n. -/
abbrev Cube (n : ℕ) := Fin n → Bit

/-- Six binary coordinates for a section of the nine-dimensional space. -/
abbrev Six := Cube 6

/-- Restrict the sign to the affine section parametrized by the given linear map. -/
def cut (g : V → ℤ) (e : Six →ₗ[ZMod 2] V) (x : V) (i : Six) := g (x + e i)

open scoped Classical in
/-- Sum of the sign over a parametrized six-dimensional section. -/
def weightSum (g : V → ℤ) (L : Six →ₗ[ZMod 2] V) (x : V) := ∑ i, cut g L x i

end Twist

/-- Coverage of every spectrum with a direction marked at `n`. -/
def ClassifyAt (n : ℕ) : Prop :=
  ∀ g : V → ℤ, Spectrum g → ∀ u, Marked g u n → Covered g

/-- Every sign function satisfying the spectrum conditions is covered. -/
def SpectrumCover : Prop := ∀ g, Spectrum g → Covered g

theorem SpectrumCover.of_full (c : Coverage) : SpectrumCover :=
  fun g s => c g s.pm s.cubic s.total

theorem SpectrumCover.of_marked (a : ClassifyAt 32) (b : ClassifyAt 128) : SpectrumCover := by
  intro g s
  obtain ⟨u,hu,h|h⟩ := s.small_radical_codimension
  · exact a g s u ⟨hu,h⟩
  · exact b g s u ⟨hu,h⟩

theorem finite_iff_spectrum_model (cov : SpectrumCover) :
    FiniteInstance ↔ ∃ A : Generator, Lift model A := by
  constructor
  · rintro ⟨g,A,s,h⟩
    obtain ⟨e,k⟩ := s.normalize (cov g s)
    exact ⟨_,h.change e k⟩
  rintro ⟨A,h⟩
  apply exists_iff.mp
  refine ⟨A.range,?_,⟨?_,?_⟩,h.allowed model_sign⟩
  · rw [LinearMap.finrank_range_of_inj (h.injective model_sign),Module.finrank_fin_fun]
  · intro i
    obtain ⟨x,hx⟩ := h.full i
    exact ⟨⟨A x,x,rfl⟩,hx⟩
  · intro i j ne
    obtain ⟨x,hx⟩ := h.separate i j ne
    exact ⟨⟨A x,x,rfl⟩,hx⟩

theorem exclude_nine (cov : SpectrumCover) (no : NoColumns) :
    ¬∃ C : Code, Module.finrank (ZMod 2) C = 9 ∧ Projective C ∧ AllowedWeights C := by
  rw [exists_iff,finite_iff_spectrum_model cov]
  exact no

theorem sharp (cov : SpectrumCover) (no : NoColumns) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  rw [maximum_iff,finite_iff_spectrum_model cov]
  exact no

theorem sharp_three (cov : SpectrumCover) (no : NoColumns) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  constructor
  · obtain ⟨d,_,w,_⟩ := Example8.example_spec
    exact ⟨_,Example8.projective,w,Example8.realizes,d⟩
  rintro _ ⟨C,pr,hw,_,rfl⟩
  exact (sharp cov no).2 ⟨C,pr,hw,rfl⟩

end LeanPool.BinaryThreeWeight.Unrestricted
