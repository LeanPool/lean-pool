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

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-! Binary linear codes in their coordinate space, with coordinate actions by pullback. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight

open Finset

/-- One of the 48 coordinate positions. -/
abbrev Position := Fin 48
/-- A binary word indexed by the 48 positions. -/
abbrev Word := Position → ZMod 2
/-- A binary linear subspace of the word space. -/
abbrev Code := Submodule (ZMod 2) Word

open scoped Classical in
/-- The Hamming weight, counted as the number of nonzero coordinates. -/
def weight (x : Word) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

open scoped Classical in
/-- Each coordinate occurs in the support of at least one codeword. -/
def FullSupport (C : Code) : Prop := ∀ i : Position, ∃ x : C, x.val i ≠ 0

open scoped Classical in
/-- Every nonzero word of the code has weight 20, 24 or 28. -/
def AllowedWeights (C : Code) : Prop :=
  ∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28

open scoped Classical in
/-- Reindexing coordinates by `p` sends each codeword back into the code. -/
def Preserves (C : Code) (p : Equiv.Perm Position) : Prop :=
  ∀ x : C, (fun i => x.val (p i)) ∈ C

/-- The three coordinate functionals sum to zero on the code. -/
def Triple (C : Code) (i j k : Position) : Prop :=
  ∀ x : C, x.val i + x.val j + x.val k = 0

open scoped Classical in
/-- The integer indicator of the triple condition on `i`, `j` and `k`. -/
noncomputable def indicator (C : Code) (i j k : Position) : ℤ := if Triple C i j k then 1 else 0

open scoped Classical in
/-- The number of ordered pairs completing the triple condition at position `k`. -/
noncomputable def pairCount (C : Code) (k : Position) : ℤ := ∑ i, ∑ j, indicator C i j k

end LeanPool.BinaryThreeWeight
