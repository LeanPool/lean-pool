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

public import LeanPool.ShortBinaryCodes.Rebuild32CosetWeights
public import LeanPool.ShortBinaryCodes.Deep32

/-! Count quotient classes first. Each class corresponds to a labelled
code, with exactly the vectors outside the common even part as its
representatives. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32 Mass32 Deep32
noncomputable section

variable {C E : Space 32} {y : W}

open scoped Classical in
/-- A nonzero class of the even part is the whole added half. -/
theorem coset_members (c : Family C) (n : ¬ ZeroCol C) (e : Family E)
    (h : low C = low E) (m : y ∈ E) (o : y ∉ EvenPart C) (w : W) :
    (EvenPart C).mkQ w = (EvenPart C).mkQ y ↔ w ∈ E ∧ w ∉ EvenPart C := by
  constructor
  · intro k
    have t : w - y ∈ EvenPart C := (Submodule.Quotient.eq _).mp k
    have a := E.add_mem (coset_le h t) m
    have b := coset_out o ⟨w-y,t⟩
    change w - y + y ∉ EvenPart C at b
    rw [sub_add_cancel] at a b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    rw [← coset_insert_eq c n e h m o] at a
    obtain ⟨x,rfl⟩ := (insert_dichotomy a).resolve_left b
    have z : (EvenPart C).mkQ x.val = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr x.property
    rw [map_add,z,zero_add]

open scoped Classical in
/-- The correspondence specifies every representative, independently of
the initial choice of a minimum representative in each code. -/
theorem coset_equiv (c : Family C) (n : ¬ ZeroCol C) :
    ∃ f : Codes C ≃ cells (EvenPart C) (fun y => distance (EvenPart C) y = 13),
      ∀ (A : Codes C) (y : W),
        (EvenPart C).mkQ y = (f A).val ↔ y ∈ A.val ∧ y ∉ EvenPart C := by
  choose r mem out _ using fun A : Codes C => coset_witness c n A.property.1 A.property.2
  let f : Codes C → cells (EvenPart C) (fun y => distance (EvenPart C) y = 13) :=
    fun A => ⟨(EvenPart C).mkQ (r A),r A,rfl,
      coset_distance c n A.property.1 A.property.2 (mem A) (out A)⟩
  have spec (A : Codes C) (y : W) :
      (EvenPart C).mkQ y = (f A).val ↔ y ∈ A.val ∧ y ∉ EvenPart C :=
    coset_members c n A.property.1 A.property.2 (mem A) (out A) y
  have inj : Function.Injective f := by
    intro A D g
    have a := (spec D (r A)).mp (congrArg Subtype.val g)
    exact Subtype.ext ((coset_insert_eq c n A.property.1 A.property.2 (mem A) (out A)).symm.trans
      (coset_insert_eq c n D.property.1 D.property.2 a.1 a.2))
  have sur : Function.Surjective f := by
    rintro ⟨_,y,rfl,d⟩
    obtain ⟨e,h,o⟩ := (coset_exact c n y).mp d
    let A : Codes C := ⟨_,e,h⟩
    exact ⟨A,Subtype.ext ((spec A y).mpr ⟨coset_insert_mem C y,o⟩).symm⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,spec⟩

open scoped Classical in
theorem coset_classes (c : Family C) (n : ¬ ZeroCol C) :
    Nat.card (cells (EvenPart C) (fun y => distance (EvenPart C) y = 13)) = copies C := by
  obtain ⟨f,_⟩ := coset_equiv c n
  exact Nat.card_congr f.symm

theorem coset_size (c : Family C) (n : ¬ ZeroCol C) : Nat.card (EvenPart C) = 512 := by
  rw [Module.natCard_eq_pow_finrank (K := B),EvenPart,finrank_span_low_nozero C c n,
    Nat.card_eq_fintype_card,ZMod.card]
  decide

theorem coset_count (c : Family C) (n : ¬ ZeroCol C) :
    Nat.card {y : W // distance (EvenPart C) y = 13} = 512 * copies C := by
  rw [split_fibres (EvenPart C) (fun y => distance (EvenPart C) y = 13) ?_,
    coset_classes c n,coset_size c n,Nat.mul_comm]
  intro y x d
  exact (layer_iff _ _ _).mp (shift_layer _ _ y x ((layer_iff _ _ _).mpr d))

theorem coset_zero_count (c : Family C) (z : ZeroCol C) :
    Nat.card {y : W // distance (EvenPart C) y = 12} = 1024 ∧
    Nat.card (cells (EvenPart C) (fun y => distance (EvenPart C) y = 12)) = 1 := by
  have a := ((family_max C c).resolve_right (fun b => b.1 z)).2.1
  rw [(coset_zero c z).1]
  have p : (fun y => distance C y = 12) = (fun y => layer C y 12) :=
    funext fun y => propext (layer_iff C y 12).symm
  change Nat.card (Subtype (fun y => distance C y = 12)) = 1024 ∧ _
  rw [p]
  exact deepest_count C a c.2.1

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
