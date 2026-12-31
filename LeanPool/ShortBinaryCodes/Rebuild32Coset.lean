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

public import LeanPool.ShortBinaryCodes.Rebuild32CosetCount

/-! Minimum representatives of the most distant cosets, both within
a single coset and over the whole distance-thirteen layer. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32 Mass32 Deep32
noncomputable section

variable {C E : Space 32} {y : W}

open scoped Classical in
theorem coset_odd_out (c : Family C) (t : wt y = 13) : y ∉ EvenPart C := by
  intro h
  have u := ((span_low C c y).mp h).2
  omega

open scoped Classical in
/-- Translation takes codewords at distance t from y bijectively to
weight-t representatives of the quotient class of y. -/
theorem coset_translate (D : Space 32) (y : W) (t : ℕ) :
    Nat.card {w : W // D.mkQ w = D.mkQ y ∧ wt w = t} = (near D y t).card := by
  let f : {x : D // wt (x.val + y) = t} → {w : W // D.mkQ w = D.mkQ y ∧ wt w = t} :=
    fun x => ⟨x.val.val + y,by
      have z : D.mkQ x.val.val = 0 := (Submodule.Quotient.mk_eq_zero D).mpr x.val.property
      rw [map_add,z,zero_add],x.property⟩
  have inj : Function.Injective f := by
    intro a b h
    have k : a.val.val + y = b.val.val + y := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (add_right_cancel k))
  have sur : Function.Surjective f := by
    rintro ⟨w,k,b⟩
    have p : w - y ∈ D := (Submodule.Quotient.eq D).mp k
    exact ⟨⟨⟨_,p⟩,by change wt (w - y + y) = t; rwa [sub_add_cancel]⟩,
      Subtype.ext (sub_add_cancel _ _)⟩
  let : Fintype D := Fintype.ofFinite D
  rw [← Nat.card_eq_of_bijective f ⟨inj,sur⟩,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

open scoped Classical in
theorem coset_representatives (c : Family C) (n : ¬ ZeroCol C) (y : W)
    (d : distance (EvenPart C) y = 13) :
    Nat.card {w : W // (EvenPart C).mkQ w = (EvenPart C).mkQ y ∧ wt w = 13} =
      countAt C 13 := by
  obtain ⟨e,h,o⟩ := (coset_exact c n y).mp d
  rw [← coset_weight_eq c e h,← coset_weight_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro w
  rw [coset_members c n e h (coset_insert_mem C y) o]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,coset_odd_out c a.2⟩,a.2⟩⟩

open scoped Classical in
theorem coset_leaders (c : Family C) (n : ¬ ZeroCol C) (y : W)
    (d : distance (EvenPart C) y = 13) :
    (near (EvenPart C) y 13).card =
      if Repeated C then 120 else if Bisect32.Triple C then 152 else 160 := by
  rw [← coset_translate,coset_representatives c n y d,coset_weight c n]

open scoped Classical in
theorem coset_all_leaders (c : Family C) (n : ¬ ZeroCol C) :
    Nat.card {w : W // distance (EvenPart C) w = 13 ∧ wt w = 13} =
      copies C * countAt C 13 := by
  let : Finite (Space 32) := Hyper32.finite_spaces
  let : Fintype (Codes C) := Fintype.ofFinite _
  let V := fun A : Codes C => {w : W // w ∈ A.val ∧ wt w = 13}
  let T := {w : W // distance (EvenPart C) w = 13 ∧ wt w = 13}
  let f : (Σ A : Codes C, V A) → T := fun ⟨A,x⟩ =>
    ⟨x.val,coset_distance c n A.property.1 A.property.2 x.property.1
      (coset_odd_out c x.property.2),x.property.2⟩
  have inserted (A : Codes C) (x : V A) :
      insertWord (EvenPart C) x.val = A.val :=
    coset_insert_eq c n A.property.1 A.property.2 x.property.1 (coset_odd_out c x.property.2)
  have inj : Function.Injective f := by
    rintro ⟨A,x⟩ ⟨D,w⟩ h
    have u : x.val = w.val := congrArg Subtype.val h
    have g : A = D := Subtype.ext ((inserted A x).symm.trans
      ((congrArg (insertWord (EvenPart C)) u).trans (inserted D w)))
    subst D
    rw [show x = w from Subtype.ext u]
  have sur : Function.Surjective f := by
    rintro ⟨y,d,t⟩
    obtain ⟨e,h,_⟩ := (coset_exact c n y).mp d
    exact ⟨⟨⟨_,e,h⟩,⟨y,coset_insert_mem C y,t⟩⟩,rfl⟩
  have eq (A : Codes C) : Nat.card (V A) = countAt C 13 :=
    (coset_weight_card A.val 13).trans (coset_weight_eq c A.property.1 A.property.2)
  change Nat.card T = _
  rw [← Nat.card_eq_of_bijective f ⟨inj,sur⟩,Nat.card_sigma]
  simp only [eq,Finset.sum_const,Finset.card_univ,smul_eq_mul,copies,Nat.card_eq_fintype_card]

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
