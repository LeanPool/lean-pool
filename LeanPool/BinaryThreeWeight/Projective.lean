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

public import LeanPool.BinaryThreeWeight.Maximum
import Mathlib.Data.Fin.VecNotation

/-! The sharpness example also realizes the three stated weights and
has pairwise distinct, nonzero binary coordinate functionals. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight

/-- Every column is nonzero and each pair of distinct columns is separated by some codeword. -/
def Projective (C : Code) : Prop :=
  FullSupport C ∧ ∀ i j : Position, i ≠ j → ∃ x : C, x.val i ≠ x.val j

/-- The code contains a word of each of the three weights 20, 24 and 28. -/
def RealizesThree (C : Code) : Prop :=
  ∀ w : ℕ, w = 20 ∨ w = 24 ∨ w = 28 → ∃ x : C, weight x.val = w

namespace Example8

-- Integer encodings of the columns, with the top row as the low bit.
-- Checking a left inverse takes only 48 evaluations of the row matrix.
private def index (v : Fin 8 → ZMod 2) : ℕ :=
  let cols : List ℕ := [4,8,12,7,11,15,5,9,13,17,33,49,67,131,195,38,58,30,
    55,27,47,83,163,243,82,162,242,133,201,77,145,225,113,196,72,140,210,98,
    178,84,168,252,102,186,222,100,184,220]
  cols.idxOf ((v 0).val + 2*(v 1).val + 4*(v 2).val + 8*(v 3).val +
    16*(v 4).val + 32*(v 5).val + 64*(v 6).val + 128*(v 7).val)

theorem projective : Projective generator.range := by
  refine ⟨example_spec.2.1, ?_⟩
  have left : ∀ i : Position, index (fun t => rows t i) = i.val := by decide +kernel
  have unit : ∀ t : Fin 8, encode (fun j => if t = j then 1 else 0) = rows t := by
    decide +kernel
  intro i j ne
  by_contra! h
  have e : (fun t => rows t i) = fun t => rows t j :=
    funext fun t => h ⟨rows t, (fun j => if t = j then 1 else 0), unit t⟩
  exact ne (Fin.ext (by rw [← left i, ← left j, e]))

theorem realizes : RealizesThree generator.range := by
  have goal (x : Message) (v : ℕ) (e : weight (encode x) = v) :
      ∃ y : generator.range, weight y.val = v := ⟨⟨generator x, x, rfl⟩, e⟩
  intro w h
  rcases h with rfl|rfl|rfl
  · exact goal ![0,0,1,0,0,0,0,0] _ (by decide +kernel)
  · exact goal ![1,0,0,0,0,0,0,0] _ (by decide +kernel)
  · exact goal ![1,0,1,0,0,0,0,0] _ (by decide +kernel)
end Example8

theorem projective_maximum_dimension_eight :
    IsGreatest {k : ℕ | ∃ C : Code, SymmetricCode C ∧ Projective C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 := by
  constructor
  · obtain ⟨dim,hs,hw,hp,cube,free⟩ := Example8.example_spec
    exact ⟨_, symmetric_of_cube hs hw _ hp cube free, Example8.projective, Example8.realizes, dim⟩
  rintro _ ⟨C,h,_,_,rfl⟩
  exact dimension_at_most_eight C h

end LeanPool.BinaryThreeWeight
