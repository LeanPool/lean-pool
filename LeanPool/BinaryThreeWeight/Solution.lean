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

public import LeanPool.BinaryThreeWeight.Involutions

/-! Triple counts and coordinate involutions for the full-support case. -/

namespace LeanPool.BinaryThreeWeight
open Finset

/-- There are 210 ordered triples of coordinates which sum to zero on every word. -/
public theorem dual_triples_ordered (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) : ∑ k, pairCount C k = 210 :=
  ordered_triples C dim hs hw

/-- Every coordinate involution preserving the code fixes a position. -/
public theorem involution_fixes_coordinate (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) (p : Equiv.Perm Position)
    (hp : Preserves C p) (h₂ : ∀ i, p (p i) = i) : ∃ i, p i = i :=
  fixed_position C dim hs hw p hp h₂

/-- Uniform even cycles include the candidate cycle types 12⁴ and 8⁶. -/
public theorem uniform_even_cycles_excluded (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) (p : Equiv.Perm Position)
    (hp : Preserves C p) (m : ℕ) (positive : 0 < m) :
    ¬ ∀ i : Position, Function.minimalPeriod p i = 2 * m :=
  no_uniform_even_cycles C dim hs hw p hp m positive

end LeanPool.BinaryThreeWeight
