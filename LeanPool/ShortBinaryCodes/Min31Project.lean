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

public import LeanPool.ShortBinaryCodes.Min31ProjectDefs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Pi

/-! Fibres of restriction to a subcode. Each unordered coordinate sum
in a fixed fibre gives a different extension of the restricted form. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
open Finset
noncomputable section

private theorem form_size {n : ℕ} (C : Space n) :
    Nat.card (Form C) = 2 ^ Module.finrank (ZMod 2) C := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Module.finrank_linearMap_self,
    Nat.card_eq_fintype_card, ZMod.card]

open scoped Classical in
/-- Each form on the subcode has exactly the same number of extensions.
The multiplicative statement avoids subtraction of natural dimensions. -/
theorem restriction_count {n : ℕ} (C D : Space n) (h : D ≤ C) (a : Form D) :
    Nat.card {f : Form C // f.comp (Submodule.inclusion h) = a} *
      2 ^ Module.finrank (ZMod 2) D = 2 ^ Module.finrank (ZMod 2) C := by
  let R : Form C →ₗ[ZMod 2] Form D :=
    { toFun := fun f => f.comp (Submodule.inclusion h)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have sur : Function.Surjective R := by
    intro b
    obtain ⟨g,eg⟩ := LinearMap.exists_extend b
    exact ⟨g.comp C.subtype,eg⟩
  choose lift section_eq using sur
  let T := {f : Form C // R f = a}
  let add : T × Form D → Form C := fun p => p.1.val + lift p.2
  have inj : Function.Injective add := by
    rintro ⟨f,b⟩ ⟨g,c⟩ e
    change f.val + lift b = g.val + lift c at e
    have v := congrArg R e
    rw [map_add, map_add, f.property, g.property, section_eq, section_eq] at v
    have eq : b = c := add_left_cancel v
    subst c
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  have onto : Function.Surjective add := by
    intro f
    let b := R f - a
    have eq : R (f - lift b) = a := by
      rw [map_sub, section_eq, show b = R f - a from rfl, sub_sub_cancel]
    exact ⟨(⟨_,eq⟩,b),sub_add_cancel f (lift b)⟩
  have count := Nat.card_congr (Equiv.ofBijective add ⟨inj,onto⟩)
  rw [Nat.card_prod, form_size D, form_size C] at count
  exact count

open scoped Classical in
/-- Passing to a subcode of codimension at most r merges at most 2^r
different unordered pair sums at any prescribed functional, including zero. -/
theorem project_bound {n r : ℕ} (C D : Space n) (h : D ≤ C)
    (rank : Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) D + r)
    (sep : DistinctSums C) (a : Form D) : (PairFibre D a).card ≤ 2^r := by
  let : Finite (Form C) := Finite.of_injective (fun f : Form C => (f : C → ZMod 2))
    (fun _ _ e => LinearMap.ext (congrFun e))
  let T := {f : Form C // f.comp (Submodule.inclusion h) = a}
  let j : PairFibre D a → T := fun p =>
    ⟨coord C p.val.1 + coord C p.val.2, (mem_filter.mp p.property).2.2⟩
  have inj : Function.Injective j := by
    intro p q e
    apply Subtype.ext
    apply Finset.card_le_one.mp (sep (j q).val)
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp p.property).2.1, congrArg Subtype.val e⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp q.property).2.1, rfl⟩
  have le := Nat.card_le_card_of_injective j inj
  rw [Nat.card_eq_fintype_card (α := ↥(PairFibre D a)), Fintype.card_coe] at le
  refine le.trans (Nat.le_of_mul_le_mul_right ?_
    (show 0 < 2 ^ Module.finrank (ZMod 2) D from pow_pos (by decide) _))
  calc
    Nat.card T * 2 ^ Module.finrank (ZMod 2) D =
        2 ^ Module.finrank (ZMod 2) C := restriction_count C D h a
    _ ≤ 2 ^ (Module.finrank (ZMod 2) D + r) := Nat.pow_le_pow_right (by decide) rank
    _ = 2 ^ r * 2 ^ Module.finrank (ZMod 2) D := by rw [pow_add, mul_comm]

end
end LeanPool.ShortBinaryCodes.General.LowDual
