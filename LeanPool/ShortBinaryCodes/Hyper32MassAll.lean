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

public import LeanPool.ShortBinaryCodes.Hyper32MassBound
public import LeanPool.ShortBinaryCodes.Hyper32MassTransfer

/-! Hyperplane census for any distance-twelve eleven-dimensional parent. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Sharp32 Sep32 Sharp32.Orbit32 Group32
noncomputable section

open scoped Classical in
/-- Hyperplanes split according to whether they contain the constant word.
The counts are on labelled positions, before passing to any equivalence relation. -/
theorem all_hyperplanes (D : Space 32) (hd : Deep32.far D) (hk : Module.finrank B D = 11) :
    Nat.card {C : Space 32 // Member D C} = 1023 ∧
    Nat.card {C : Space 32 // IsComplement D C} = 1024 ∧
    Nat.card {C : Space 32 // C ≤ D ∧ Module.finrank B C = 10} = 2047 := by
  have extD := Parent32.forced D hd hk
  have members : Nat.card {C : Space 32 // Member D C} = 1023 := by
    rcases parent_exhaustion D extD hk with h|h
    · exact (members_congr h).trans (count_internal rows3 good3)
    · exact (members_congr h).trans (count_internal rows5 good5)
  have others := (selfComplementary D extD hk).2.1
  refine ⟨members,others,?_⟩
  let : Finite (Space 32) := finite_spaces
  let H := {C : Space 32 // C ≤ D ∧ Module.finrank B C = 10}
  let A := {C : Space 32 // Member D C}
  let B' := {C : Space 32 // IsComplement D C}
  let f : A ⊕ B' → H := Sum.elim
    (fun x => ⟨x.val,x.property.1,x.property.2.1⟩)
    (fun y => ⟨y.val,y.property.le,(complement_spec D extD hk _ y.property).2⟩)
  have sep (x : A) (y : B') (e : x.val = y.val) : False :=
    y.property.avoids (e ▸ x.property.2.2)
  have inj : Function.Injective f := by
    rintro (x|y) (x'|y') h
    · have e : x = x' := Subtype.ext (congrArg (fun v : H => v.val) h)
      rw [e]
    · exact (sep x y' (congrArg Subtype.val h)).elim
    · exact (sep x' y (congrArg Subtype.val h.symm)).elim
    · have e : y = y' := Subtype.ext (congrArg (fun v : H => v.val) h)
      rw [e]
  have sur : Function.Surjective f := by
    rintro ⟨C,le,k⟩
    by_cases o : ones ∈ C
    · exact ⟨.inl ⟨C,le,k,o⟩,rfl⟩
    have g : line ≤ D := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr extD.1)
    have h : extension C = D :=
      Submodule.eq_of_le_of_finrank_eq (sup_le le g) (by rw [extension_finrank C o,k,hk])
    exact ⟨.inr ⟨C,(disjoint_line_iff C).mpr o,h⟩,rfl⟩
  have e := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Nat.card_sum] at e
  exact e.symm.trans (congrArg₂ Nat.add members others)

end
end LeanPool.ShortBinaryCodes.General.Hyper32
