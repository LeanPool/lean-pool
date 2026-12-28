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

public import LeanPool.ShortBinaryCodes.Hyper32MassTransfer
public import LeanPool.ShortBinaryCodes.Aut32Mass

/-! Mass on labelled coordinates by number of optimal extensions. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Sharp32 Sep32 Sharp32.Orbit32 Group32
noncomputable section

open scoped Classical in
/-- Orbit counting with possibly different stabilizer orders. The weights
are chosen so that order(r i) * weights(i) is a common denominator q. -/
theorem weighted_count {q n : ℕ} (V : Space 32 → Prop) (r : Fin n → Space 32)
    (perm : ∀ i C, Equivalent C (r i) → V C)
    (sep : ∀ i j, Equivalent (r i) (r j) → i = j)
    (cov : ∀ C, V C → ∃ i, Equivalent C (r i))
    (weights : Fin n → ℕ)
    (hw : ∀ i, order (r i) * weights i = q)
    (t : ℕ → Prop) [DecidablePred t] :
    Nat.card {C : Space 32 // V C ∧ t (parentCount C)} * q =
      (∑ i, if t (parentCount (r i)) then weights i else 0) * Nat.factorial 32 := by
  let : Finite (Space 32) := finite_spaces
  let A := fun i => {C : Space 32 // Equivalent C (r i) ∧ t (parentCount C)}
  let T := {C : Space 32 // V C ∧ t (parentCount C)}
  let f : (Σ i, A i) → T := fun x =>
    ⟨x.2.val,perm x.1 _ x.2.property.1,x.2.property.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e : x.val = y.val := congrArg Subtype.val h
    have k : Equivalent x.val (r j) := e.symm ▸ y.property.1
    have ij := sep i j (x.property.1.symm.trans k)
    subst j
    have g : x = y := Subtype.ext e
    rw [g]
  have sur : Function.Surjective f := by
    rintro ⟨C,v,d⟩
    obtain ⟨i,e⟩ := cov C v
    exact ⟨⟨i,⟨C,e,d⟩⟩,rfl⟩
  have each (i : Fin n) : Nat.card (A i) * q =
      (if t (parentCount (r i)) then weights i else 0) * Nat.factorial 32 := by
    by_cases u : t (parentCount (r i))
    · rw [ite_eq_left u]
      have m : Nat.card (A i) * order (r i) = 1 * Nat.factorial 32 := by
        refine Group32.mass (fun E => Equivalent E (r i) ∧ t (parentCount E))
          (fun _ : Fin 1 => r i) ?_ (fun _ _ _ => Subsingleton.elim _ _) ?_ (fun _ => rfl)
        · intro _ E e
          exact ⟨e.symm, (parentCount_congr e) ▸ u⟩
        · intro E e
          exact ⟨0,e.1.symm⟩
      rw [← hw i,← mul_assoc,m,one_mul,mul_comm]
    · have : IsEmpty (A i) := ⟨fun x => u ((parentCount_congr x.property.1) ▸ x.property.2)⟩
      rw [ite_eq_right u,Nat.card_of_isEmpty,zero_mul,zero_mul]
  have e := Nat.card_eq_of_bijective f ⟨inj,sur⟩
  rw [Nat.card_sigma] at e
  change Nat.card T * q = _
  rw [← e,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => each i)

open scoped Classical in
/-- Labelled counts, with the degree-one and degree-two parts shown
separately. The flag count checks out as 3040 + 2*527 = 2*2047. -/
theorem labelled_counts (V : Space 32 → Prop) (r : Fin 9 → Space 32)
    (valid : ∀ i, V (r i))
    (sep : ∀ i j, Equivalent (r i) (r j) → i = j)
    (cov : ∀ C, V C → ∃ i, Equivalent C (r i))
    (entry : ∀ i, order (r i) = ![5, 155, 5, 155, 10, 20, 10, 20, 160] i ∧
      parentCount (r i) = ![1, 1, 1, 1, 1, 2, 1, 2, 2] i)
    (defn : ∀ C, V C ↔ Deep32.far C ∧ Module.finrank B C = 10 ∧
      ∃ D : Space 32, Deep32.far D ∧ Module.finrank B D = 11 ∧ C ≤ D) :
    Nat.card {C : Space 32 // V C} * 4960 = 3567 * Nat.factorial 32 ∧
    Nat.card {C : Space 32 // V C ∧ parentCount C = 1} * 4960 = 3040 * Nat.factorial 32 ∧
    Nat.card {C : Space 32 // V C ∧ parentCount C = 2} * 4960 = 527 * Nat.factorial 32 := by
  have perm (i : Fin 9) (C : Space 32) (e : Equivalent C (r i)) : V C := by
    obtain ⟨h,k,D,hD,kD,le⟩ := (defn _).mp (valid i)
    refine (defn C).mpr ⟨far_congr e.symm h,e.finrank.trans k,?_⟩
    obtain ⟨p,hp⟩ := e.symm
    let E := D.map (pull p).toLinearMap
    have cp : Carries D E p := mem_map_pull p D
    have de : Equivalent D E := ⟨p,cp⟩
    exact ⟨E,far_congr de hD,de.finrank.symm.trans kD,le_image hp cp le⟩
  let w : Fin 9 → ℕ := ![992,32,992,32,496,248,496,248,31]
  have hw (i : Fin 9) : order (r i) * w i = 4960 := by
    rw [(entry i).1]
    exact (show ∀ j : Fin 9, ![5,155,5,155,10,20,10,20,160] j * w j = 4960
      from by unfold w; decide +kernel) i
  have count (t : ℕ → Prop) [DecidablePred t] := weighted_count V r perm sep cov w hw t
  let d : Fin 9 → ℕ := ![1,1,1,1,1,2,1,2,2]
  have degrees' (i : Fin 9) : parentCount (r i) = d i := (entry i).2
  have total : ∑ i, w i = 3567 := by unfold w; decide +kernel
  have one : (∑ i, if d i = 1 then w i else 0) = 3040 := by unfold d w; decide +kernel
  have two : (∑ i, if d i = 2 then w i else 0) = 527 := by unfold d w; decide +kernel
  refine ⟨?_,?_,?_⟩
  · simpa only [and_true,ite_true,total] using count (fun _ => True)
  · simpa only [degrees',one] using count (fun k => k = 1)
  · simpa only [degrees',two] using count (fun k => k = 2)

end
end LeanPool.ShortBinaryCodes.General.Hyper32
