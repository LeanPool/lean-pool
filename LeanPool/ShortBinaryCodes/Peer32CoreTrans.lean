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

public import LeanPool.ShortBinaryCodes.Peer32CoreDefs
import all LeanPool.ShortBinaryCodes.Aut32Moves
import Mathlib.GroupTheory.OrderOfElement

/-! All automorphisms of either labelled parent whose square is trivial are translations. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Group32 Sharp32
noncomputable section

namespace Slides

theorem reset (x a : I) : (x ^^^ a) ^^^ a = x :=
  (by decide +kernel : ∀ i j : I, (i ^^^ j) ^^^ j = i) x a

/-- Translation of coordinate labels by the indicated binary vector. -/
def slide (a : I) : P where
  toFun i := i ^^^ a
  invFun i := i ^^^ a
  left_inv i := reset i a
  right_inv i := reset i a

theorem twice (a : I) : slide a * slide a = 1 :=
  Equiv.Perm.ext (fun i => reset i a)

private theorem sends (a : I) : slide a 0 = a :=
  (by decide +kernel : ∀ i : I, 0 ^^^ i = i) a

private theorem zero (a : I) : a ^^^ 0 = a :=
  (by decide +kernel : ∀ i : I, i ^^^ 0 = i) a

open scoped Classical in
private theorem slide_mem (a : I) : slide a ∈ isometries D3 := by
  by_cases ha : a = 0
  · subst a
    rw [show slide 0 = 1 from Equiv.Perm.ext zero]
    exact Subgroup.one_mem _
  obtain ⟨k,hk⟩ := reaches _ ha
  have stable : R^k ∈ isometries D3 := (isometries D3).pow_mem stable3 _
  have move : translation ∈ isometries D3 := shift _ (.inl rfl)
  have lin : ∀ x y : I, (R^k) (x ^^^ y) = ((R^k) x ^^^ (R^k) y) ^^^ (R^k) 0 :=
    in_affine stable
  have hzero : (R^k) 0 = 0 := by
    clear hk stable lin
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; rfl
  have yes : ∀ i : I, translation i = i ^^^ 1 := by decide +kernel
  have shuffle : R^k * translation = slide a * R^k := by
    apply Equiv.Perm.ext
    intro i
    rw [Equiv.Perm.mul_apply,yes,lin,hzero,hk,zero]
    rfl
  have tr := (isometries D3).mul_mem ((isometries D3).mul_mem stable move)
    ((isometries D3).inv_mem stable)
  rwa [shuffle,mul_assoc,mul_inv_cancel,mul_one] at tr

open scoped Classical in
/-- The stabilizer of zero in the common automorphism group. -/
private def fixers : Subgroup P where
  carrier := {p | p ∈ isometries D3 ∧ p 0 = 0}
  one_mem' := ⟨Subgroup.one_mem _,rfl⟩
  mul_mem' := by
    rintro p q ⟨hp,hp0⟩ ⟨hq,hq0⟩
    exact ⟨(isometries D3).mul_mem hp hq,by rw [Equiv.Perm.mul_apply,hq0,hp0]⟩
  inv_mem' := by
    rintro p ⟨hp,hp0⟩
    exact ⟨(isometries D3).inv_mem hp,p.symm_apply_eq.mpr hp0.symm⟩

open scoped Classical in
private theorem linear (p : P) (hp : p ∈ isometries D3) : slide (p 0) * p ∈ fixers := by
  refine ⟨(isometries D3).mul_mem (slide_mem _) hp,?_⟩
  exact (by decide +kernel : ∀ a : I, a ^^^ a = 0) (p 0)

open scoped Classical in
/-- Removing the translation component gives 32 copies of the stabilizer. -/
private theorem odd : Nat.card fixers = 155 := by
  let f : I × fixers → isometries D3 := fun t =>
    ⟨slide t.1 * t.2.val,(isometries D3).mul_mem (slide_mem _) t.2.property.1⟩
  have eval (a : I) (q : fixers) : (f (a,q)).val 0 = a := by
    change slide a (q.val 0) = a
    rw [show q.val 0 = 0 from q.property.2,sends]
  have inj : Function.Injective f := by
    rintro ⟨a,q⟩ ⟨b,r⟩ h
    have zeroAt := congrArg (fun s : isometries D3 => s.val 0) h
    rw [eval,eval] at zeroAt
    subst b
    have t : slide a * q.val = slide a * r.val := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel t))
  have sur : Function.Surjective f := by
    rintro ⟨p,hp⟩
    refine ⟨(p 0,⟨_,linear p hp⟩),Subtype.ext ?_⟩
    change slide (p 0) * (slide (p 0) * p) = p
    rw [← mul_assoc,twice,one_mul]
  have n := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Nat.card_prod, Nat.card_fin,card3] at n
  omega

open scoped Classical in
private theorem linear_id {q : P} (hq : q ∈ fixers) (h2 : q * q = 1) : q = 1 := by
  let t : fixers := ⟨q,hq⟩
  have hs : t*t = 1 := Subtype.ext h2
  have h : t ^ Nat.card fixers = 1 := pow_card_eq_one'
  rw [odd,show 155 = 2*77+1 by decide,pow_succ,pow_mul,pow_two,hs,one_pow,one_mul] at h
  exact congrArg Subtype.val h

open scoped Classical in
private theorem square {p : P} (hp : p ∈ isometries D3) (h2 : p * p = 1) :
    p = slide (p 0) := by
  have af : ∀ x y : I, p (x ^^^ y) = (p x ^^^ p y) ^^^ p 0 := in_affine hp
  have inv (i : I) : p (p i) = i := DFunLike.congr_fun h2 i
  have sq : slide (p 0) * p * (slide (p 0) * p) = 1 := by
    apply Equiv.Perm.ext
    intro i
    change p (p i ^^^ p 0) ^^^ p 0 = i
    rw [af,inv,inv,zero,reset]
  have lin := linear_id (linear p hp) sq
  have hh := congrArg (fun t : P => slide (p 0) * t) lin
  rwa [← mul_assoc,twice,one_mul,mul_one] at hh

open scoped Classical in
theorem involutions {D : Space 32} (h : D = D3 ∨ D = D5) (p : P) :
    p ∈ isometries D ∧ p*p = 1 ↔ ∃ a : I, p = slide a := by
  have eq : isometries D = isometries D3 := by
    rcases h with rfl|rfl
    · rfl
    · exact (common_group card3 card5).symm
  rw [eq]
  refine ⟨fun hp => ⟨_,square hp.1 hp.2⟩,?_⟩
  rintro ⟨a,rfl⟩
  exact ⟨slide_mem a, twice a⟩

end Slides

end
end LeanPool.ShortBinaryCodes.General.Peer32
