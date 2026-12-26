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

public import LeanPool.BinaryThreeWeight.OriginTwo
public import LeanPool.BinaryThreeWeight.OriginFour
public import LeanPool.BinaryThreeWeight.RankRoute

/-! Original length, dimension, weight set and projectivity.
Only the normal-form classification is left in the three corollaries. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Joint.Check

theorem no_columns : NoColumns := from_branches two_impossible four_impossible

theorem model_excluded : ¬∃ A : Generator, Lift model A := no_columns

theorem nine_of_spectrum (cov : SpectrumCover) :
    ¬∃ C : Code, Module.finrank (ZMod 2) C = 9 ∧ Projective C ∧ AllowedWeights C :=
  exclude_nine cov no_columns

theorem maximum_of_spectrum (cov : SpectrumCover) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  sharp cov no_columns

theorem three_of_spectrum (cov : SpectrumCover) :
    IsGreatest {k : ℕ | ∃ C : Code, Projective C ∧ AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  sharp_three cov no_columns

end LeanPool.BinaryThreeWeight.Unrestricted
