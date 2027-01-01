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

public import LeanPool.ShortBinaryCodes.Peer32Generators
public import LeanPool.ShortBinaryCodes.Hyper32Iso

/-! The five-dimensional affine action in the given coordinate labelling. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Group32 Sharp32 Hyper32
noncomputable section

private theorem val_add (x y : I) : (x ^^^ y).val = x.val ^^^ y.val :=
  Fin.xor_val_of_two_pow (w := 5) x y

private theorem shuffle (x y z : I) : ((x ^^^ y) ^^^ z) ^^^ y = x ^^^ z := by
  apply Fin.ext
  simp only [val_add]
  rw [Nat.xor_assoc,Nat.xor_comm z.val y.val,← Nat.xor_assoc,Nat.xor_assoc x.val,
    Nat.xor_self,Nat.xor_zero]

private theorem three (p : P) (h : ∀ x y : I, p (x ^^^ y) = (p x ^^^ p y) ^^^ p 0)
    (x y z : I) : p ((x ^^^ y) ^^^ z) = (p x ^^^ p y) ^^^ p z := by
  rw [h,h,shuffle]

/-- Permutations preserving the binary affine combination of any two
points and the origin. The coordinate bits have weights 1, 2, 4, 8 and 16. -/
def affine : Subgroup P where
  carrier := {p | ∀ x y : I, p (x ^^^ y) = (p x ^^^ p y) ^^^ p 0}
  one_mem' := by
    intro x y
    exact (by decide +kernel : ∀ i : I, i = i ^^^ 0) (x ^^^ y)
  mul_mem' := by
    intro p q hp hq x y
    rw [Equiv.Perm.mul_apply,hq,three p hp]
    rfl
  inv_mem' := by
    intro p hp x y
    apply p.injective
    rw [three p hp]
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Fin.isValue]
    exact (by decide +kernel : ∀ i : I, i = i ^^^ 0) (x ^^^ y)

theorem in_affine : isometries D3 ≤ affine := by
  apply generated
  · change ∀ x y : I, translation (x ^^^ y) = (translation x ^^^ translation y) ^^^ translation 0
    decide +kernel
  · change ∀ x y : I, frobenius (x ^^^ y) = (frobenius x ^^^ frobenius y) ^^^ frobenius 0
    decide +kernel
  · change ∀ x y : I, R (x ^^^ y) = (R x ^^^ R y) ^^^ R 0
    decide +kernel

open scoped Classical in
theorem match_mem : matchPerm ∈ affine := by
  change ∀ x y : I, matchPerm (x ^^^ y) = (matchPerm x ^^^ matchPerm y) ^^^ matchPerm 0
  decide +kernel

end
end LeanPool.ShortBinaryCodes.General.Peer32
