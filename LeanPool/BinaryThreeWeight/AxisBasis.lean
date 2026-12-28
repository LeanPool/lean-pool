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

public import LeanPool.BinaryThreeWeight.FibreBasis
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.Ring

/-! Simultaneous coordinates for two independent signs on a group of order eight. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias Slice

variable {X : Type} [AddCommGroup X] {A C : X → ℤ}

open scoped Classical in
theorem axis (h : NontrivialSign A) (k : NontrivialSign C) (ne : A ≠ C) :
    ∃ v, A v = -1 ∧ C v = 1 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  obtain ⟨y,hy⟩ := h.2.2
  rcases k.1 y with e|e
  · exact ⟨y,hy,e⟩
  rcases h.1 x with a|a
  · have t : C x = -1 := (k.1 x).resolve_left (by omega)
    exact ⟨x+y,by simp [h.ch.2,a,hy],by simp [k.ch.2,t,e]⟩
  exact ⟨x,a,(k.1 x).resolve_right (by omega)⟩

open scoped Classical in
theorem joint [Fintype X] (n : Fintype.card X = 8) (dbl : ∀ x : X, x + x = 0)
    (h : Ch A) (k : Ch C) : ∃ u, u ≠ 0 ∧ A u = 1 ∧ C u = 1 := by
  let t (x : X) : Bool × Bool := (decide (A x = 1),decide (C x = 1))
  have bad : ¬Function.Injective t := by
    intro ht
    have e := Fintype.card_le_of_injective _ ht
    rw [n,Fintype.card_prod,Fintype.card_bool] at e
    omega
  unfold Function.Injective at bad
  simp only [not_forall] at bad
  obtain ⟨x,y,hxy,xy⟩ := bad
  simp only [t,Prod.mk.injEq,decide_eq_decide] at hxy
  refine ⟨x+y,fun e => xy (add_right_cancel (e.trans (dbl y).symm)),?_,?_⟩
  · rw [h.2]
    rcases h.1 x with a|a <;> rcases h.1 y with b|b <;> rw [a,b] <;> first | decide | omega
  rw [k.2]
  rcases k.1 x with a|a <;> rcases k.1 y with b|b <;> rw [a,b] <;> first | decide | omega

open scoped Classical in
/-- Return zero for a zero bit and `x` for a one bit. -/
def takeBit (x : X) (i : Slice.Bit) := if i = 0 then 0 else x

theorem take_add (dbl : ∀ x : X, x + x = 0) (x : X) (i j : Slice.Bit) :
    takeBit x (i+j) = takeBit x i + takeBit x j := by
  rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;>
    simp [takeBit,show (1:Slice.Bit)+1=0 by decide,dbl]

/-- The additive map sending three bits to the corresponding sum of `v`, `w` and `u`. -/
def pack (dbl : ∀ x : X, x + x = 0) (v w u : X) : B3 →+ X where
  toFun z := takeBit v z.1 + takeBit w z.2.1 + takeBit u z.2.2
  map_zero' := by simp [takeBit]
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,take_add dbl]
    ac_rfl

/-- Sign of the first bit of a triple. -/
def leftBit (z : B3) := bitSign z.1
/-- Sign of the second bit of a triple. -/
def rightBit (z : B3) := bitSign z.2.1

open scoped Classical in
theorem axes [Fintype X] (n : Fintype.card X = 8) (dbl : ∀ x : X, x + x = 0)
    (h : NontrivialSign A) (k : NontrivialSign C) (ne : A ≠ C) :
    ∃ e : B3 ≃+ X, (∀ z, A (e z) = leftBit z) ∧ (∀ z, C (e z) = rightBit z) := by
  obtain ⟨v,av,cv⟩ := axis h k ne
  obtain ⟨w,cw,aw⟩ := axis k h (Ne.symm ne)
  obtain ⟨u,nu,au,cu⟩ := joint n dbl h.ch k.ch
  let e := pack dbl v w u
  have a (z : B3) : A (e z) = leftBit z := by
    change A (_ + _ + _) = _
    simp only [h.ch.2,takeBit,apply_ite A,h.ch.zero,av,aw,au,leftBit,bitSign]
    simp
  have c (z : B3) : C (e z) = rightBit z := by
    change C (_ + _ + _) = _
    simp only [k.ch.2,takeBit,apply_ite C,k.ch.zero,cv,cw,cu,rightBit,bitSign]
    simp
  have inj : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    rintro ⟨i,j,r⟩ eq
    have z := a (i,j,r)
    have t := c (i,j,r)
    rw [eq,h.ch.zero] at z
    rw [eq,k.ch.zero] at t
    obtain rfl := (by decide : ∀ i, 1 = bitSign i → i = 0) i z
    obtain rfl := (by decide : ∀ i, 1 = bitSign i → i = 0) j t
    rcases bit_cases r with rfl|rfl
    · rfl
    simp [e,pack,takeBit,nu] at eq
  exact ⟨AddEquiv.ofBijective e ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp [B3,Slice.Bit,n]⟩),a,c⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
