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

public import LeanPool.ShortBinaryCodes.Min32SetTest
public import LeanPool.ShortBinaryCodes.Min32RankRows
public import LeanPool.ShortBinaryCodes.Min31WitnessData
import all LeanPool.ShortBinaryCodes.Min31WitnessData

/-! Lookup tables for the four ambient generator matrices. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

namespace Seeds

open scoped Classical in
/-- Exponent 3 or 5, with zero column z=true or full support z=false. -/
def parent (z e : Bool) : Space 32 :=
  if z then Mark32.base e else Test.model e

open scoped Classical in
/-- Evaluate the coefficient mask in the chosen length-32 parent. -/
def word (z e : Bool) (k : ℕ) :=
  if z then (load Test.L (idx k) ^^^ load (Min31.Witness.Q e) (idx (k >>> 5)))
  else Test.word e k

open scoped Classical in
theorem word_mem (z e : Bool) (k : ℕ) :
    digits (word z e k) ∈ parent z e := by
  cases z
  · exact Test.word_mem e k
  · simp only [parent,word,↓reduceIte,xor_add]
    exact (Mark32.base e).add_mem (Min31.Witness.L_mem e _) (Min31.Witness.Q_mem e _)

open scoped Classical in
theorem rows (z e : Bool) (a b c d f t : ℕ)
    (h : ∀ i : Fin 32, load t i = word z e (five i a b c d f)) (i : Fin 32) :
    digits (load t i) ∈ parent z e := by
  rw [h]
  exact word_mem z e _

end Seeds

end
end LeanPool.ShortBinaryCodes.General.Min32
