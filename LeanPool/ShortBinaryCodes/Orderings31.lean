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

public import LeanPool.ShortBinaryCodes.OrderMass

/-! Cyclic orderings are counted before quotienting by code equivalence.
The shift is fixed, and we count subspaces rather than generator matrices. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.CyclicMass
open Finset Pad31
noncomputable section

/-- Permutations of the 31 coordinate positions. -/
abbrev P := Equiv.Perm (Fin 31)
/-- The standard one-step cyclic shift on 31 positions. -/
def shift : P := Equiv.addRight 1
/-- Conjugate the standard shift by a coordinate permutation. -/
def rotate (p : P) : P := p * shift * p⁻¹

theorem step (p : P) (i : Fin 31) : rotate p (p i) = p (i+1) := by
  change p (shift (p.symm (p i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

section
open Fin.NatCast

theorem step_pow (p : P) (k : ℕ) (i : Fin 31) :
    (rotate p ^ k) (p i) = p (i + (k : Fin 31)) := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [pow_succ',Equiv.Perm.mul_apply,h,step,Nat.cast_succ,add_assoc]

open scoped Classical in
theorem order_rotate (p : P) : orderOf (rotate p) = 31 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply Equiv.Perm.ext
    intro i
    obtain ⟨j,rfl⟩ := p.surjective i
    rw [step_pow,show ((31:ℕ) : Fin 31) = 0 by decide,add_zero]
    rfl
  · intro e
    have h := step p 0
    rw [e,Equiv.Perm.one_apply,zero_add] at h
    exact (by decide : (0:Fin 31) ≠ 1) (p.injective h)

/-- The cycle and the image of the origin determine an ordering. -/
theorem determines {p r : P} (h : rotate p = rotate r) (e : p 0 = r 0) :
    p = r := by
  apply Equiv.Perm.ext
  intro i
  have t := step_pow p i.val 0
  rw [e,h,step_pow,zero_add] at t
  have u : (i.val : Fin 31) = i := Fin.cast_val_eq_self i
  rw [u] at t
  exact t.symm

end

open scoped Classical in
theorem ordering (q : P) (ho : orderOf q = 31) (b : Fin 31) :
    ∃ p : P, rotate p = q ∧ p 0 = b := by
  have card : Fintype.card (Fin 31) = 31 := Fintype.card_fin _
  have cyc := Equiv.Perm.isCycle_of_prime_order'' (σ := q)
    (by rw [card]; decide) (ho.trans card.symm)
  have all : q.supportFinset = univ :=
      eq_univ_of_card _ (cyc.orderOf.symm.trans (ho.trans card.symm))
  have moved (i : Fin 31) : q i ≠ i :=
      Equiv.Perm.mem_supportFinset_iff.mp (by rw [all]; exact mem_univ _)
  let f (i : Fin 31) := (q ^ i.val) b
  have sur : Function.Surjective f := by
    intro j
    obtain ⟨k,hk',e⟩ := (cyc.sameCycle (moved b) (moved j)).exists_pow_eq'
    exact ⟨⟨k,hk'.trans_eq ho⟩,e⟩
  let p : P := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,rfl⟩)
  refine ⟨p,?_,?_⟩
  · apply Equiv.Perm.ext
    intro i
    obtain ⟨j,rfl⟩ := p.surjective i
    rw [step]
    change (q ^ ((j.val + 1) % 31)) b = q ((q ^ j.val) b)
    have eq : (j.val + 1) % 31 = (j.val + 1) % orderOf q := by rw [ho]
    rw [eq,pow_mod_orderOf,pow_succ',Equiv.Perm.mul_apply]
  · change (q ^ (0:ℕ)) b = b
    rw [pow_zero]; rfl

open scoped Classical in
theorem ordering_count (G : Subgroup P) (h : Nat.card G = 155) :
    Nat.card {p : P // rotate p ∈ G} = 930 := by
  let T := {p : P // rotate p ∈ G}
  let Q := {q : G // orderOf q = 31}
  let f : T → Q × Fin 31 := fun p =>
    (⟨⟨rotate p.val,p.property⟩, (Subgroup.orderOf_coe _).symm.trans (order_rotate p.val)⟩,
      p.val 0)
  have inj : Function.Injective f := by
    intro p q e
    have r : rotate p.val = rotate q.val := congrArg (fun u : Q × Fin 31 => u.1.val.val) e
    exact Subtype.ext (determines r (congrArg Prod.snd e))
  have sur : Function.Surjective f := by
    rintro ⟨q,b⟩
    have hq : orderOf q.val.val = 31 := (Subgroup.orderOf_coe _).trans q.property
    obtain ⟨p,e,m⟩ := ordering q.val.val hq b
    have mem : rotate p ∈ G := e.symm ▸ q.val.property
    exact ⟨⟨p,mem⟩,Prod.ext (Subtype.ext (Subtype.ext e)) m⟩
  have n : Nat.card Q = 30 := order_count 31 5 (by decide) (by decide) h
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Nat.card_prod,n,Nat.card_fin]

end
end LeanPool.ShortBinaryCodes.General.CyclicMass
