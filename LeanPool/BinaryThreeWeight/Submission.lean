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

public import LeanPool.BinaryThreeWeight.Arbitrary
meta import LeanPoolLinters.Challenge

/-! Three statements about binary codes of length 48 with prescribed nonzero weights. -/

challenge_pair

open LeanPool.BinaryThreeWeight

public theorem problem_maximum_arbitrary_columns :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ Module.finrank (ZMod 2) C = k} 8 :=
  LeanPool.BinaryThreeWeight.maximum_arbitrary_columns

public theorem problem_arbitrary_dimension_bound :
    ∀ (C : Code) (_hw : AllowedWeights C),
      Module.finrank (ZMod 2) C ≤ 8 :=
  LeanPool.BinaryThreeWeight.arbitrary_dimension_bound

public theorem problem_maximum_arbitrary_three :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  LeanPool.BinaryThreeWeight.maximum_arbitrary_three
