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

public import LeanPool.BinaryThreeWeight.EightWalsh
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Coordinates adapted to the two nonexceptional slice centres. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias Slice

/-- A triple of binary coefficients. -/
abbrev B3 := Slice.Bit × Slice.Bit × Slice.Bit
/-- A pair of binary coefficients. -/
abbrev B2 := Slice.Bit × Slice.Bit
/-- A pair of coordinates together with three binary coefficients. -/
abbrev Space (X Y : Type) := (X × Y) × B3

theorem bit_cases (i : Slice.Bit) : i = 0 ∨ i = 1 := (by decide : ∀ j : Slice.Bit, j = 0 ∨ j = 1) _
theorem tag_dbl (i : B2) : i+i = 0 := (by decide : ∀ j : B2, j+j = 0) _
open scoped Classical in
theorem tag_indep (i j : B2) (ni : i ≠ 0) (nj : j ≠ 0) (ij : j ≠ i) : i+j ≠ 0 := by
  revert i j; decide +kernel

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
variable {g : V → ℤ} {a b l : Frequency} {u p q : V}

/-- The embedded point plus the linear combination of `p`, `q` and `u` selected by three bits. -/
def assemble (e : X × Y ≃+ subgroup a b l) (p q u : V) : Space X Y →+ V where
  toFun t := embed e t.1 + t.2.1 • p + t.2.2.1 • q + t.2.2.2 • u
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]
    ac_rfl

open scoped Classical in
/-- The direction `u` has tag zero and `l u = 1`, and `p` and `q` have distinct nonzero tags. -/
structure BasisOK (a b l : Frequency) (u p q : V) : Prop where
  au : a u = 0
  bu : b u = 0
  lu : l u = 1
  np : tag a b p ≠ 0
  nq : tag a b q ≠ 0
  npq : tag a b q ≠ tag a b p

theorem inj (e : X × Y ≃+ subgroup a b l) (h : BasisOK a b l u p q) :
    Function.Injective (assemble e p q u) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,i,j,k⟩ z
  change embed e v + i • p + j • q + k • u = 0 at z
  have ut : tag a b (k • u) = 0 := by
    simp [tag,map_smul,h.au,h.bu]
  have t := congrArg (tag a b) z
  simp only [tag_add,embed_tag,ut,zero_add,add_zero,
    show tag a b 0 = 0 by simp [tag]] at t
  have ii : i = 0 ∧ j = 0 := by
    rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact (h.nq (by simpa [tag] using t)).elim
    · exact (h.np (by simpa [tag] using t)).elim
    rw [one_smul,one_smul] at t
    exact (tag_indep _ _ h.np h.nq h.npq t).elim
  obtain ⟨rfl,rfl⟩ := ii
  simp only [zero_smul,add_zero] at z
  have el : l (embed e v) = 0 := ((mem_group _ _ _ _).mp (e v).property).2
  have ku := congrArg l z
  rw [map_add,el,zero_add,map_smul,h.lu,smul_eq_mul,mul_one,map_zero] at ku
  subst k
  rw [zero_smul,add_zero] at z
  have v0 : v = 0 := (map_eq_zero_iff e e.injective).mp (Subtype.ext z)
  subst v
  rfl

variable [Fintype X] [Fintype Y]
open scoped Classical in
/-- The additive equivalence defined by the chosen embedding and three directions. -/
noncomputable def basisEquiv (e : X × Y ≃+ subgroup a b l)
    (h : BasisOK a b l u p q) (n : Fintype.card X = 8) (m : Fintype.card Y = 8) :
    Space X Y ≃+ V :=
  AddEquiv.ofBijective (assemble e p q u)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj e h,by
      simp only [Space,B3,Slice.Bit,Fintype.card_prod,ZMod.card,n,m,card]⟩)

omit [Fintype X] [Fintype Y] in
open scoped Classical in
theorem fibre (e : X × Y ≃+ subgroup a b l) (h : BasisOK a b l u p q)
    {v : V} (z : tag a b v = tag a b (p + q)) :
    ∃ t : X × Y, ∃ k : Slice.Bit, v = p+q+embed e t+k • u := by
  let k := l (v+(p+q))
  let r := v+(p+q)+k • u
  have tag0 : tag a b r = 0 := by
    rw [show r = _ from rfl,tag_add,tag_add,z,tag_dbl,zero_add]
    simp [tag,h.au,h.bu]
  have lr : l r = 0 := by
    rw [show r = _ from rfl,map_add,map_smul,h.lu,smul_eq_mul,mul_one]
    exact (by decide : ∀ x : Slice.Bit, x+x = 0) _
  have hr : r ∈ subgroup a b l :=
    (mem_group _ _ _ _).mpr ⟨⟨congrArg Prod.fst tag0,congrArg Prod.snd tag0⟩,lr⟩
  obtain ⟨t,ht⟩ := e.surjective ⟨r,hr⟩
  refine ⟨t,k,?_⟩
  rw [show embed e t = r from congrArg Subtype.val ht]
  unfold r
  calc
    _ = v + ((p+q)+(p+q)) + (k • u+k • u) := by rw [dbl,dbl,add_zero,add_zero]
    _ = _ := by ac_rfl

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
