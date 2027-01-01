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

public import LeanPool.ShortBinaryCodes.Aut32Moves
import all LeanPool.ShortBinaryCodes.Aut32Moves
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-! The same coordinate labelling works for the two groups. We build
4960 distinct common elements by fixing the image of 0, then the image
of 1, then using the five Frobenius images of 2. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Group32
open Sep32

/-- The intersection of the two parent automorphism groups. -/
private abbrev Both := isometries D3 ⊓ isometries D5
/-- Triples containing a position, an index modulo 31 and an index modulo 5. -/
private abbrev Parameter := I × Fin 31 × Fin 5

private theorem rot_mem : R ∈ Both := ⟨stable3,stable5⟩

private theorem common_zero (x : I) : ∃ p : Both, p.val 0 = x := by
  by_cases hx : x = 0
  · exact ⟨1,hx.symm⟩
  obtain ⟨k,rfl⟩ := reaches x hx
  have ht : T ∈ Both := ⟨shift _ (.inl rfl),shift _ (.inr rfl)⟩
  exact ⟨⟨_,Both.mul_mem (Both.pow_mem rot_mem k) ht⟩,rfl⟩

private theorem rotation_zero (k : ℕ) : (R ^ k) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih]; rfl

private theorem rotation_one (j : Fin 31) : (R ^ j.val) 1 = orbit j :=
  (walk _).trans (congrArg orbit (Fin.ext (Nat.mod_eq_of_lt j.isLt)))

private theorem frobenius_fix (i : Fin 5) : (F ^ i.val) 0 = 0 ∧ (F ^ i.val) 1 = 1 :=
  (by decide +kernel : ∀ j : Fin 5, (F ^ j.val) 0 = 0 ∧ (F ^ j.val) 1 = 1) i

private theorem many_shared : 4960 ≤ Nat.card Both := by
  let z (i : I) := Classical.choose (common_zero i)
  have hz (i : I) : (z i).val 0 = i := Classical.choose_spec (common_zero i)
  have hf : F ∈ Both := ⟨square _ (.inl rfl),square _ (.inr rfl)⟩
  let f : Parameter → Both := fun a =>
    ⟨(z a.1).val * (R^a.2.1.val * F^a.2.2.val),
      Both.mul_mem (z a.1).property
        (Both.mul_mem (Both.pow_mem rot_mem _) (Both.pow_mem hf _))⟩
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
  exact n.symm.trans_le (Nat.card_le_card_of_injective f inj)

private theorem all_shared (G : Subgroup P) (le : Both ≤ G) (n : Nat.card G = 4960) :
    Both = G := by
  let i : Both → G := fun p => ⟨_,le p.property⟩
  have inj : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (fun z : G => z.val) e)
  have sur := (inj.bijective_of_nat_card_le (n.trans_le many_shared)).2
  refine le_antisymm le ?_
  intro g hg
  obtain ⟨a,h⟩ := sur ⟨g,hg⟩
  have eg : a.val = g := congrArg (fun z : G => z.val) h
  exact eg ▸ a.property

theorem common_group (h3 : Nat.card (isometries D3) = 4960)
    (h5 : Nat.card (isometries D5) = 4960) : isometries D3 = isometries D5 :=
  (all_shared _ inf_le_left h3).symm.trans (all_shared _ inf_le_right h5)

end LeanPool.ShortBinaryCodes.General.Group32
