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

public import LeanPool.ShortBinaryCodes.Mass32Incidence

/-! Same-coset counts written directly as cardinalities of ordered tuples.
These counts have no ambient multiplicity factor. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Mass32
open Finset
open Class32 (supp cancelFun)
noncomputable section

open scoped Classical in
/-- Other weight-six representatives in the same coset as u. -/
private def partners (D : Space 32) (u : Vec32) : Finset Vec32 :=
  (words 6).filter fun v => u ≠ v ∧ u+v ∈ D

open scoped Classical in
private theorem partners_mem {D : Space 32} {u v : Vec32} :
    v ∈ partners D u ↔ wt v = 6 ∧ u ≠ v ∧ u+v ∈ D := by
  rw [partners,mem_filter,mem_words]

private theorem cancel_right (u v : Vec32) : u+v+u = v := by
  rw [add_right_comm,cancelFun,zero_add]

private theorem cancel_left (u v : Vec32) : u+(v+u) = v := by
  rw [← add_assoc,cancel_right]

open scoped Classical in
private theorem partners_card (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (u : Vec32) (hu : wt u = 6) : (partners D u).card = (through D u).card := by
  rw [← other_neighbours D hd u hu]
  have membership : ∀ v : Vec32, v ∈ partners D u ↔ wt v = 6 ∧ u ≠ v ∧ u + v ∈ D :=
    fun _ => partners_mem
  generalize partners D u = s at membership ⊢
  refine card_bij' (fun v hv => ⟨u+v,((membership v).mp hv).2.2⟩)
    (fun a _ => a.val+u) ?_ ?_ (fun v _ => cancel_right u v)
    (fun a _ => Subtype.ext (cancel_left u a.val))
  · intro v hv
    obtain ⟨h,ne,_⟩ := (membership v).mp hv
    rw [mem_erase,mem_near]
    refine ⟨?_,?_⟩
    · intro e
      apply ne
      funext i
      exact (Class32.sumzero _ _).mp (congrArg (fun a : D => a.val i) e)
    · change wt (u+v+u) = 6
      rw [cancel_right,h]
  · intro a ha
    obtain ⟨ne,h⟩ := mem_erase.mp ha
    refine (membership (a.val + u)).mpr ⟨mem_near.mp h,?_,?_⟩
    · intro e
      apply ne
      apply Subtype.ext
      change a.val = 0
      rw [← cancel_left u a.val,← e,cancelFun]
    · rw [cancel_left]
      exact a.property

open scoped Classical in
/-- Distinct ordered pairs of weight-six words in a common coset. -/
theorem same_coset_pairs (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {p : Vec32 × Vec32 // wt p.1 = 6 ∧ wt p.2 = 6 ∧
      p.1 ≠ p.2 ∧ p.1 + p.2 ∈ D} = 458304 := by
  have row (u : Vec32) :
      (∑ v : Vec32, if wt u = 6 ∧ wt v = 6 ∧ u ≠ v ∧ u+v ∈ D then 1 else 0) =
        if wt u = 6 then (through D u).card else 0 := by
    by_cases hu : wt u = 6
    · rw [ite_eq_left hu,← partners_card D hd u hu,← card_filter]
      apply congrArg Finset.card
      ext v
      simp only [hu,true_and,mem_filter,mem_univ,partners_mem]
    · simp [hu]
  rw [nat_card_eq_sum,Fintype.sum_prod_type,sum_congr rfl (fun u _ => row u),← sum_filter]
  exact first_through D hd hk

open scoped Classical in
private theorem distinct_pairs (s : Finset Vec32) :
    (∑ v : Vec32, ∑ w : Vec32, if v ∈ s ∧ w ∈ s ∧ v ≠ w then 1 else 0) =
      s.card * (s.card-1) := by
  have row (v : Vec32) :
      (∑ w : Vec32, if v ∈ s ∧ w ∈ s ∧ v ≠ w then 1 else 0) =
        if v ∈ s then s.card - 1 else 0 := by
    by_cases hv : v ∈ s
    · rw [ite_eq_left hv,← card_erase_of_mem hv,← card_filter]
      apply congrArg Finset.card
      ext w
      simp only [mem_filter,mem_univ,true_and,hv,mem_erase]
      exact ⟨fun h => ⟨Ne.symm h.2,h.1⟩,fun h => ⟨h.2,Ne.symm h.1⟩⟩
    · simp [hv]
  rw [sum_congr rfl (fun v _ => row v),← sum_filter,
    show univ.filter (fun v => v ∈ s) = s by ext; simp,sum_const,nsmul_eq_mul,Nat.cast_id]

open scoped Classical in
/-- Distinct ordered triples of weight-six words in a common coset.
Membership of both sums with the first entry suffices by linearity. -/
theorem same_coset_triples (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hint : Intersections D) :
    Nat.card {p : Vec32 × Vec32 × Vec32 //
      wt p.1 = 6 ∧ (wt p.2.1 = 6 ∧ p.1 ≠ p.2.1 ∧ p.1 + p.2.1 ∈ D) ∧
      (wt p.2.2 = 6 ∧ p.1 ≠ p.2.2 ∧ p.1 + p.2.2 ∈ D) ∧ p.2.1 ≠ p.2.2} = 89280 := by
  have row (u : Vec32) :
      (∑ p : Vec32 × Vec32, if wt u = 6 ∧ (wt p.1 = 6 ∧ u ≠ p.1 ∧ u + p.1 ∈ D) ∧
        (wt p.2 = 6 ∧ u ≠ p.2 ∧ u + p.2 ∈ D) ∧ p.1 ≠ p.2 then 1 else 0) =
      if wt u = 6 then (through D u).card * ((through D u).card - 1) else 0 := by
    by_cases hu : wt u = 6
    · rw [ite_eq_left hu,← partners_card D hd u hu,← distinct_pairs,Fintype.sum_prod_type]
      simp only [partners_mem,hu,true_and]
    · simp [hu]
  rw [nat_card_eq_sum,Fintype.sum_prod_type,sum_congr rfl (fun u _ => row u),← sum_filter]
  have identity (m : ℕ) : m * (m - 1) + m = m^2 := by
    cases m with
    | zero => decide
    | succ m => rw [Nat.succ_sub_one,sq,Nat.mul_succ]
  have e := sum_congr (s₁ := words 6) rfl (fun y _ => identity (through D y).card)
  rw [sum_add_distrib,first_through D hd hk,second_through D hd hk hint] at e
  change (∑ y ∈ words 6, (through D y).card * ((through D y).card - 1)) = 89280
  omega

end
end LeanPool.ShortBinaryCodes.General.Mass32
