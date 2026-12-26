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

public import LeanPool.ShortBinaryCodes.Pad31Orders
import Mathlib.Algebra.Group.Equiv.Defs

/-! Appending a zero coordinate preserves the actual automorphism group
when the original code has full support. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pad31
noncomputable section

theorem lift_one : liftPerm 1 = 1 := by
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact lift_last _
  · exact lift_cast _ _

open scoped Classical in
theorem lift_mul (p q : Equiv.Perm (Fin 31)) :
    liftPerm (p*q) = liftPerm p * liftPerm q := by
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Equiv.Perm.mul_apply,lift_last,lift_last,lift_last]
  · rw [Equiv.Perm.mul_apply,lift_cast,lift_cast,lift_cast,Equiv.Perm.mul_apply]

/-- The homomorphism lifting code automorphisms to the zero-padded image. -/
def liftHom (C : Space 31) : isometries31 C →* Sep32.isometries (pad C) where
  toFun p := ⟨liftPerm p.val,(lift_iff C C p.val).mpr p.property⟩
  map_one' := Subtype.ext lift_one
  map_mul' p q := Subtype.ext (lift_mul p.val q.val)

open scoped Classical in
theorem liftHom_bijective (C : Space 31) (hu : ∀ i : Fin 31, ∃ x : C, x.val i ≠ 0) :
    Function.Bijective (liftHom C) := by
  let : Fintype (isometries31 C) := Fintype.ofFinite _
  let : Fintype (Sep32.isometries (pad C)) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro p q h
    exact Subtype.ext (lift_injective (congrArg Subtype.val h))
  · rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact automorphisms_pad C hu

open scoped Classical in
/-- The isomorphism sends a permutation to its extension fixing the new point. -/
def liftIso (C : Space 31) (hu : ∀ i : Fin 31, ∃ x : C, x.val i ≠ 0) :
    isometries31 C ≃* Sep32.isometries (pad C) :=
  MulEquiv.ofBijective (liftHom C) (liftHom_bijective C hu)

theorem automorphism_isomorphism (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    ∃ e : isometries31 C ≃* Sep32.isometries (pad C),
      ∀ p : isometries31 C, (e p).val = liftPerm p.val :=
  ⟨liftIso C (full_support C hc hk),fun _ => rfl⟩

end
end LeanPool.ShortBinaryCodes.General.Pad31
