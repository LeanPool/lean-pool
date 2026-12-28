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

public import LeanPool.ShortBinaryCodes.Rebuild32Number

/-! Coordinate automorphisms of the family of minimum supports.
Their index over code automorphisms ignores an inequivalent companion. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
noncomputable section

open Mass32 Deep32 Peer32
variable {C E U V : Space 32} {i j : Fin 32} {p : P}

open scoped Classical in
/-- The permutation preserves and reflects membership in the minimum-word system. -/
def Sym (C : Space 32) (p : P) := ∀ w : W, w ∈ low C ↔ pull p w ∈ low C
/-- Order of the stabilizer of the minimum-word system. -/
def symSize (C : Space 32) := Nat.card {p : P // Sym C p}
/-- Equivalent codes with exactly the same labelled minimum words. -/
abbrev Peers (C : Space 32) := {E : Space 32 // Equivalent C E ∧ low C = low E}

open scoped Classical in
theorem carries_low (b : Carries C E p) (w : W) :
    w ∈ low C ↔ pull p w ∈ low E :=
  and_congr (b w) (by rw [pull_weight])

open scoped Classical in
theorem order_ratio (C : Space 32) :
    symSize C = Nat.card (Peers C) * Group32.order C := by
  let g (Y : Peers C) := Classical.choose Y.property.1
  have hg (Y : Peers C) : Carries C Y.val (g Y) := Classical.choose_spec Y.property.1
  let f : Peers C × (isometries C) → {p : P // Sym C p} :=
    fun ⟨Y,t⟩ => ⟨t.val * g Y,fun w => by
      have h := carries_low (Carries.trans t.property (hg Y)) w
      rw [← Y.property.2] at h
      exact h⟩
  have inj : Function.Injective f := by
    rintro ⟨X,i⟩ ⟨Y,j⟩ eq
    have hh : i.val * g X = j.val * g Y := congrArg Subtype.val eq
    have a := Carries.trans i.property (hg X)
    rw [hh] at a
    have xy : X = Y := Subtype.ext
      (Hyper32.carries_unique_image a (Carries.trans j.property (hg Y)))
    subst Y
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel hh))
  have sur : Function.Surjective f := by
    rintro ⟨q,hq⟩
    have a := act C q
    have b : low C = low (acted C q) := by
      ext w
      obtain ⟨u,rfl⟩ := (pull q).surjective w
      exact (hq u).symm.trans (carries_low a u)
    let Y : Peers C := ⟨acted C q,Peer32.same a,b⟩
    refine ⟨(Y,⟨_,a.trans (hg Y).symm⟩),Subtype.ext ?_⟩
    change q * (g Y)⁻¹ * g Y = q
    rw [mul_assoc,inv_mul_cancel,mul_one]
  have t := Nat.card_eq_of_bijective f ⟨inj,sur⟩
  rw [Nat.card_prod] at t
  exact t.symm

open scoped Classical in
theorem peers_two (c : Family C) (a : Ambiguous C)
    (sameType : ∀ E, Family E → low C = low E → Equivalent C E) :
    Nat.card (Peers C) = 2 := by
  let f : Peers C → Codes C := fun x => ⟨_,carries_family x.property.1 c,x.property.2⟩
  have b : Function.Bijective f := by
    constructor
    · exact fun _ _ h => Subtype.ext (congrArg (fun y : Codes C => y.val) h)
    · rintro ⟨E,e,h⟩
      exact ⟨⟨E,sameType E e h,h⟩,rfl⟩
  exact (Nat.card_eq_of_bijective f b).trans
    (show copies C = 2 by rw [copies_value c,ite_eq_left a])

open scoped Classical in
theorem peers_one (c : Family C) (e : Family E) (h : low C = low E) (t : ¬ Equivalent C E) :
    Nat.card (Peers C) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨C,Equivalent.refl _,rfl⟩,?_⟩
  rintro ⟨U,g,k⟩
  apply Subtype.ext
  change U = C
  by_contra r
  have neq : E ≠ C := by rintro rfl; exact t (Equivalent.refl _)
  have a := split_unique c e (carries_family g c) h k neq r
  exact t (a.symm ▸ g)

/-- Tags for which two equivalent reconstructions share the labelled system. -/
def twice (i : Tag) := i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 8

instance (i : Tag) : Decidable (twice i) := by unfold twice; infer_instance

open scoped Classical in
theorem count_peers (x : Idx) (f : Equivalent C (Mark32.rep x)) :
    Nat.card (Peers C) = if twice x.2 then 2 else 1 := by
  have c := carries_family f.symm (valid x)
  by_cases u : x.2 = 2
  · obtain ⟨E,e,h,t⟩ := (alt_not_equiv x f).mpr u
    rw [peers_one c e h t,u,ite_eq_right (show ¬ twice 2 by unfold twice;decide)]
  have sameType (E : Space 32) (e : Family E) (h : low C = low E) : Equivalent C E := by
    by_contra n
    exact u ((alt_not_equiv x f).mp ⟨E,e,h,n⟩)
  split
  · rename_i b
    exact peers_two c ((ambiguous_tag x f).mpr (Or.inr b)) sameType
  rename_i b
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨C,Equivalent.refl _,rfl⟩,?_⟩
  rintro ⟨E,g,h⟩
  apply Subtype.ext
  change E = C
  by_contra n
  exact b (((ambiguous_tag x f).mp ⟨E,carries_family g c,h,n⟩).resolve_left u)

/-- Order of the minimum-word stabilizer for each tag. -/
def table (i : Tag) : ℕ := ![155,5,5,20,1,2,1,2,2,1] i

open scoped Classical in
theorem sym_table (x : Idx) (f : Equivalent C (Mark32.rep x)) :
    symSize C = table x.2 := by
  rw [order_ratio,count_peers x f,Group32.order_congr f,Group32.order_isometries,
    Mark32.rep,model_order]
  exact (by decide +kernel :
    ∀ j : Tag, (if twice j then 2 else 1) * Mark32.size j = table j) x.2

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
