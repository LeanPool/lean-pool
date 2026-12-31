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

public import LeanPool.ShortBinaryCodes.Complete32
import all LeanPool.ShortBinaryCodes.Aut32Moves
import all LeanPool.ShortBinaryCodes.Aut32GroupCommon
public import Mathlib.GroupTheory.Perm.Sign

/-! A generator test for the parent group, and its sign. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Group32
noncomputable section

/-- Translation by the first basis vector in the five-bit coordinate chart. -/
def translation : P where
  toFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30]
  invFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The Frobenius permutation in the polynomial basis. -/
def frobenius : P where
  toFun := ![0,1,4,5,16,17,20,21,10,11,14,15,26,27,30,31,13,12,9,8,29,28,25,24,7,6,3,2,23,22,19,18]
  invFun := ![0,1,27,26,2,3,25,24,19,18,8,9,17,16,10,11,4,5,31,30,6,7,29,28,23,22,12,13,21,20,14,15]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

open scoped Classical in
/-- A subgroup containing these three permutations contains every parent automorphism. -/
theorem generated (G : Subgroup P) (ht : translation ∈ G) (hf : frobenius ∈ G) (hr : R ∈ G) :
    isometries D3 ≤ G := by
  let H := isometries D3 ⊓ G
  have ht' : T ∈ H := ⟨shift _ (.inl rfl),ht⟩
  have rot : R ∈ H := ⟨stable3,hr⟩
  have hf' : F ∈ H := ⟨square _ (.inl rfl),hf⟩
  have zeroAt (x : I) : ∃ p : H, p.val 0 = x := by
    by_cases hx : x = 0
    · exact ⟨1,hx.symm⟩
    obtain ⟨k,rfl⟩ := reaches x hx
    exact ⟨⟨_,H.mul_mem (H.pow_mem rot k) ht'⟩,rfl⟩
  let z (i : I) := Classical.choose (zeroAt i)
  have hz (i : I) : (z i).val 0 = i := Classical.choose_spec (zeroAt i)
  let f : Parameter → H := fun a =>
    ⟨(z a.1).val * (R^a.2.1.val * F^a.2.2.val),
      H.mul_mem (z a.1).property
        (H.mul_mem (H.pow_mem rot _) (H.pow_mem hf' _))⟩
  have inj : Function.Injective f := by
    rintro ⟨a,j,u⟩ ⟨b,k,v⟩ eq
    have he : (z a).val * (R^j.val * F^u.val) = (z b).val * (R^k.val * F^v.val) :=
      congrArg Subtype.val eq
    have zero := DFunLike.congr_fun he 0
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
      (frobenius_fix u).1,(frobenius_fix v).1,rotation_zero,rotation_zero,hz,hz] at zero
    subst b
    have he' := mul_left_cancel he
    have one := DFunLike.congr_fun he' 1
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,(frobenius_fix u).2,
      (frobenius_fix v).2,rotation_one,rotation_one] at one
    have hj : j = k := (by decide +kernel : ∀ r s, orbit r = orbit s → r = s) j k one
    subst k
    have two := DFunLike.congr_fun (mul_left_cancel he') 2
    have hu : u = v := (by decide +kernel :
      ∀ r s : Fin 5, (F ^ r.val) 2 = (F ^ s.val) 2 → r = s) u v two
    rw [hu]
  have n : Nat.card Parameter = 4960 := by
    rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin,Nat.card_fin]
  have lower := n.symm.trans_le (Nat.card_le_card_of_injective f inj)
  let g : H → isometries D3 := fun x => ⟨x.val,x.property.1⟩
  have mono : Function.Injective g :=
    fun _ _ he => Subtype.ext (congrArg (fun x : isometries D3 => x.val) he)
  intro p hp
  obtain ⟨x,hx⟩ := (mono.bijective_of_nat_card_le (card3.trans_le lower)).2 ⟨p,hp⟩
  have eq : x.val = p := congrArg Subtype.val hx
  exact eq ▸ x.property.2

open Equiv.Perm (sign)

/-- Product of the listed coordinate transpositions, with the first factor on the left. -/
def switches : List (Fin 32 × Fin 32) → P
  | [] => 1
  | (i,j) :: l => Equiv.swap i j * switches l

open scoped Classical in
theorem sign_list (l : List (Fin 32 × Fin 32)) (h : ∀ a ∈ l, a.1 ≠ a.2) :
    sign (switches l) = (-1) ^ l.length := by
  -- Keep the concrete sign map out of the reductions in the list induction.
  suffices ∀ f : P → ℤˣ, f 1 = 1 → (∀ a b, f (a * b) = f a * f b) →
      (∀ i j, i ≠ j → f (Equiv.swap i j) = -1) → f (switches l) = (-1) ^ l.length by
    exact this sign Equiv.Perm.sign_one Equiv.Perm.sign_mul (fun _ _ => Equiv.Perm.sign_swap)
  intro f one mul swap
  induction l with
  | nil => rw [switches, one, List.length_nil, pow_zero]
  | cons a l ih =>
    obtain ⟨i, j⟩ := a
    rw [switches, mul, swap i j (h (i, j) List.mem_cons_self),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), List.length_cons, pow_succ']

theorem translate_even : sign translation = 1 := by
  let l : List (Fin 32 × Fin 32) :=
    [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),
     (16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31)]
  have eq : translation = switches l := by
    apply Equiv.Perm.ext
    unfold l; decide +kernel
  rw [eq,sign_list l (by unfold l; decide +kernel)]
  unfold l; decide +kernel

theorem frobenius_even : sign frobenius = 1 := by
  let l : List (Fin 32 × Fin 32) :=
    [(2,4),(3,5),(4,16),(5,17),(6,20),(7,21),(8,10),(9,11),
     (10,14),(11,15),(12,26),(13,27),(14,30),(15,31),(16,27),(17,26),
     (18,31),(19,30),(20,29),(21,28),(22,25),(23,24),(24,28),(25,29)]
  have eq : frobenius = switches l := by
    apply Equiv.Perm.ext
    unfold l; decide +kernel
  rw [eq,sign_list l (by unfold l; decide +kernel)]
  unfold l; decide +kernel

theorem rotate_even : sign R = 1 := by
  let l : List (Fin 32 × Fin 32) :=
    [(1,2),(2,4),(3,6),(4,8),(5,10),(6,12),(7,14),(8,16),
     (9,18),(10,20),(11,22),(12,24),(13,26),(14,28),(15,30),(16,20),
     (17,28),(18,20),(19,24),(20,26),(21,30),(22,26),(23,26),(24,30),
     (25,26),(26,28),(27,30),(28,29),(29,31),(30,31)]
  have eq : R = switches l := by
    apply Equiv.Perm.ext
    unfold l; decide +kernel
  rw [eq,sign_list l (by unfold l; decide +kernel)]
  unfold l; decide +kernel

open scoped Classical in
theorem parent_even {D : Space 32} (h : D = D3 ∨ D = D5)
    {p : P} (hp : Carries D D p) : sign p = 1 := by
  have g : p ∈ isometries D3 := by
    rcases h with rfl|rfl
    · exact hp
    · rw [common_group card3 card5]; exact hp
  exact generated (sign : P →* _).ker translate_even frobenius_even rotate_even g

end
end LeanPool.ShortBinaryCodes.General.Peer32
