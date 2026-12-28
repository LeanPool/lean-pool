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

public import LeanPool.ShortBinaryCodes.Mark32Classes

/-! Labelled counts from the unmarked permutation action. The factor of two
for repeated columns is accounted for in the actual group order. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Mark32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

/-- A denominator divisible by every group order. -/
def coeff (i : Tag) : ℕ := ![2,62,62,31,310,310,310,310,310,310] i

theorem formula (j : Idx) : Group32.order (rep j) * coeff j.2 = 310 := by
  rw [Group32.order_isometries, rep, model_order]
  exact (by decide +kernel : ∀ i : Tag, size i * coeff i = 310) j.2

open scoped Classical in
theorem mass (t : Space 32 → Prop) (take : Tag → Bool)
    (select : ∀ j C, Equivalent C (rep j) → (t C ↔ take j.2 = true)) :
    Nat.card {C : Space 32 // Family C ∧ t C} * 155 =
      (∑ i, if take i then coeff i else 0) * Nat.factorial 32 := by
  let : Finite (Space 32) :=
    Finite.of_injective (fun C : Space 32 => (C : Set W)) (fun _ _ h => SetLike.coe_injective h)
  let V := fun j => {C : Space 32 // Equivalent C (rep j) ∧ t C}
  let T := {C : Space 32 // Family C ∧ t C}
  let f : (Σ j, V j) → T := fun x =>
    ⟨x.2.val,carries_family x.2.property.1.symm (valid x.1),x.2.property.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e : x.val = y.val := congrArg Subtype.val h
    have k : Equivalent x.val (rep j) := e.symm ▸ y.property.1
    have ij := unique i j (x.property.1.symm.trans k)
    subst j
    have g : x = y := Subtype.ext e
    rw [g]
  have sur : Function.Surjective f := by
    rintro ⟨C,v,d⟩
    obtain ⟨i,e⟩ := covers C v
    exact ⟨⟨i,⟨C,e,d⟩⟩,rfl⟩
  have each (j : Idx) : Nat.card (V j) * 310 =
      (if take j.2 then coeff j.2 else 0) * Nat.factorial 32 := by
    by_cases u : take j.2 = true
    · rw [ite_eq_left u]
      have m : Nat.card (V j) * Group32.order (rep j) = 1 * Nat.factorial 32 := by
        refine Group32.mass (fun E => Equivalent E (rep j) ∧ t E)
          (fun _ : Fin 1 => rep j) ?_ (fun _ _ _ => Subsingleton.elim _ _) ?_ (fun _ => rfl)
        · intro _ E e
          exact ⟨e.symm, (select j E e.symm).mpr u⟩
        · intro E e
          exact ⟨0,e.1.symm⟩
      rw [← formula j,← mul_assoc,m,one_mul,mul_comm]
    · have : IsEmpty (V j) := ⟨fun x => u ((select j _ x.property.1).mp x.property.2)⟩
      rw [ite_eq_right u,Nat.card_of_isEmpty,zero_mul,zero_mul]
  have e := Nat.card_eq_of_bijective f ⟨inj,sur⟩
  rw [Nat.card_sigma] at e
  have h : Nat.card T * 310 =
      (∑ j : Idx, if take j.2 then coeff j.2 else 0) * Nat.factorial 32 := by
    rw [← e,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => each i)
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_mul] at h
  let m := (∑ i, if take i then coeff i else 0) * Nat.factorial 32
  change Nat.card T * 310 = m + m at h
  change Nat.card T * 155 = m
  omega

open scoped Classical in
theorem labelled : Nat.card {C : Space 32 // Family C} * 155 = 2017 * Nat.factorial 32 := by
  have h := mass (fun _ => True) (fun _ => true) (by simp)
  have z : (∑ i : Tag, if true = true then coeff i else 0) = 2017 := by decide +kernel
  rw [z] at h
  simpa only [and_true] using h

end
end LeanPool.ShortBinaryCodes.General.Mark32
