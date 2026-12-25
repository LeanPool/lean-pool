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

public import LeanPool.ShortBinaryCodes.Distribution32
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-! Actual complements of the all-ones line in a binary length-32 code. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32
noncomputable section

/-- The length-32 word with every coordinate equal to one. -/
def ones : Fin 32 → ZMod 2 := fun _ => 1

/-- The one-dimensional subspace spanned by the all-ones word. -/
def line : Space 32 := Submodule.span (ZMod 2) {ones}

/-- Adjoin the all-ones word to a binary linear code. -/
def extension (C : Space 32) : Space 32 := C ⊔ line

/-- The sum equality in particular implies that E lies in D. -/
def IsComplement (D E : Space 32) : Prop :=
  Disjoint E line ∧ extension E = D

/-- The all-ones word belongs to D. Apart from zero and this word,
only the three indicated weights may occur. -/
def ExtendedAllowed (D : Space 32) : Prop :=
  ones ∈ D ∧ ∀ x : D, x ≠ 0 → x.val ≠ ones →
    wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20

/-- Count subspaces inside a fixed D, without taking a quotient by permutations. -/
def ComplementCounts (D : Space 32) : Prop :=
  (∀ E : Space 32, IsComplement D E → Allowed E ∧ Module.finrank (ZMod 2) E = 10) ∧
  Nat.card {E : Space 32 // IsComplement D E} = 1024 ∧
  Nat.card {E : Space 32 // IsComplement D E ∧ zeros E = 1} = 32 ∧
  Nat.card {E : Space 32 // IsComplement D E ∧ zeros E = 0} = 992

/-- The prescribed parent weight counts at 0, 12, 16, 20 and 32. -/
def ExtendedSpectrum (D : Space 32) : Prop :=
  countAt D 0 = 1 ∧ countAt D 12 = 496 ∧ countAt D 16 = 1054 ∧
    countAt D 20 = 496 ∧ countAt D 32 = 1

/-- Add the all-ones word precisely on inputs where the functional is one. -/
def twist (C : Space 32) (f : C →ₗ[ZMod 2] ZMod 2) :
    C →ₗ[ZMod 2] (Fin 32 → ZMod 2) where
  toFun x := x.val + f x • ones
  map_add' x y := by
    change x.val + y.val + f (x+y) • ones =
      x.val + f x • ones + (y.val + f y • ones)
    rw [map_add, add_smul]
    abel
  map_smul' a x := by
    change a • x.val + f (a • x) • ones = a • (x.val + f x • ones)
    rw [map_smul, smul_add, smul_assoc]

/-- The image of the code under the twist determined by the functional. -/
def graph (C : Space 32) (f : C →ₗ[ZMod 2] ZMod 2) : Space 32 :=
  (twist C f).range

/-- The linear functional reading a specified coordinate of a codeword. -/
def coordinate (C : Space 32) (i : Fin 32) : C →ₗ[ZMod 2] ZMod 2 where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end LeanPool.ShortBinaryCodes.General.Sharp32
