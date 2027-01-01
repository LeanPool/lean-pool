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
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! On 31 coordinates, an automorphism of order 31 is a single 31-cycle.
Listing coordinates in its orbit gives a cyclic representative. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pad31
open Finset
noncomputable section

open scoped Classical in
/-- The original labelling admits a transitive permutation of order 31. -/
theorem transitive_cycle (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    ∃ p : Equiv.Perm (Fin 31),
      (∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ C) ∧
      orderOf p = 31 ∧ p.IsCycle ∧
      ∀ i j : Fin 31, ∃ k : ℕ, k < 31 ∧ (p ^ k) i = j := by
  have prime : Nat.Prime 31 := by decide
  let : Fact (Nat.Prime 31) := ⟨prime⟩
  have div : 31 ∣ Nat.card (isometries31 C) := by
    rw [← order_isometries31,automorphisms C hc hk]
    decide
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 31 div
  have ho : orderOf x.val = 31 := (Subgroup.orderOf_coe x).trans hx
  have card : Fintype.card (Fin 31) = 31 := Fintype.card_fin _
  have cyc : x.val.IsCycle := Equiv.Perm.isCycle_of_prime_order''
    (by rw [card]; exact prime) (ho.trans card.symm)
  have all : x.val.supportFinset = univ :=
      eq_univ_of_card _ (cyc.orderOf.symm.trans (ho.trans card.symm))
  have moved (i : Fin 31) : x.val i ≠ i :=
      Equiv.Perm.mem_supportFinset_iff.mp (by rw [all]; exact mem_univ _)
  refine ⟨x.val,x.property,ho,cyc,?_⟩
  intro i j
  obtain ⟨k,hk',e⟩ := (cyc.sameCycle (moved i) (moved j)).exists_pow_eq'
  exact ⟨k,hk'.trans_eq ho,e⟩

open scoped Classical in
/-- Code membership is invariant under the standard cyclic shift by one. -/
def Cyclic31 (C : Space 31) : Prop :=
  ∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (i+1)) ∈ C

open scoped Classical in
theorem cyclic_representative (C : Space 31) (hc : Allowed31 C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    ∃ D : Space 31, Equivalent31 C D ∧ Allowed31 D ∧
      Module.finrank (ZMod 2) D = 10 ∧ Cyclic31 D := by
  obtain ⟨p,hp,ord,_,orbit⟩ := transitive_cycle C hc hk
  let f : Fin 31 → Fin 31 := fun i => (p ^ i.val) 0
  have sur : Function.Surjective f := by
    intro j
    obtain ⟨k,lk,eq⟩ := orbit 0 j
    exact ⟨⟨k,lk⟩,eq⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,rfl⟩)
  have step (i : Fin 31) : e (i+1) = p (e i) := by
    change (p ^ ((i.val + 1) % 31)) 0 = p ((p ^ i.val) 0)
    have eq : (i.val + 1) % 31 = (i.val + 1) % orderOf p := by rw [ord]
    rw [eq,pow_mod_orderOf,pow_succ',Equiv.Perm.mul_apply]
  let D := C.map (pull31 e).toLinearMap
  have h : Carries31 C D e := carries_map C e
  have a : Equivalent31 C D := ⟨e,h⟩
  refine ⟨D,a,a.allowed hc,a.finrank.symm.trans hk,?_⟩
  intro w
  let v : Fin 31 → ZMod 2 := fun i => w (e.symm i)
  have g := (h v).symm.trans ((hp v).trans (h _))
  have init : (fun i => v (e i)) = w := by funext i; simp [v]
  have rot : (fun i => v (p (e i))) = (fun i => w (i+1)) := by
    funext i
    rw [← step]
    exact congrFun init (i+1)
  rw [init,rot] at g
  exact g

/-- Both inequivalent classes can be represented using the same shift. -/
theorem two_cyclic_classes :
    ∃ R : Fin 2 → Space 31,
      (∀ i, Allowed31 (R i) ∧ Module.finrank (ZMod 2) (R i) = 10 ∧ Cyclic31 (R i)) ∧
      (∀ i j, Equivalent31 (R i) (R j) → i = j) ∧
      ∀ C : Space 31, Allowed31 C → Module.finrank (ZMod 2) C = 10 →
        ∃! i, Equivalent31 C (R i) := by
  obtain ⟨R,h,sep,cov⟩ := two_classes
  have ex (i : Fin 2) := cyclic_representative (R i) (h i).1 (h i).2
  let S (i : Fin 2) := Classical.choose (ex i)
  have eq (i : Fin 2) : Equivalent31 (R i) (S i) := (Classical.choose_spec (ex i)).1
  have unique (i j : Fin 2) (e : Equivalent31 (S i) (S j)) : i = j :=
    sep i j ((eq i).trans (e.trans (eq j).symm))
  refine ⟨S,fun i => (Classical.choose_spec (ex i)).2,unique,?_⟩
  intro C hc hk
  obtain ⟨i,hi,_⟩ := cov C hc hk
  have found := hi.trans (eq i)
  exact ⟨i,found,fun j hj => unique j i (hj.symm.trans found)⟩

end
end LeanPool.ShortBinaryCodes.General.Pad31
