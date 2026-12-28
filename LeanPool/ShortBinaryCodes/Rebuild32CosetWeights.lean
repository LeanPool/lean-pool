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

public import LeanPool.ShortBinaryCodes.Rebuild32CosetBase

/-! A weight-thirteen word always occurs in the added half. Its
multiplicity depends only on the original minimum words. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32 Mass32 Deep32
noncomputable section

variable {C E : Space 32} {y : W}

open scoped Classical in
theorem coset_weight_card (C : Space 32) (t : ℕ) :
    Nat.card {w : W // w ∈ C ∧ wt w = t} = countAt C t := by
  let f : {w : W // w ∈ C ∧ wt w = t} ≃ {x : C // wt x.val = t} := {
    toFun := fun w => ⟨⟨w.val,w.property.1⟩,w.property.2⟩
    invFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let : Fintype C := Fintype.ofFinite C
  rw [Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

theorem coset_pair_sum (c : Family C) :
    countAt C 12 + countAt C 13 = 310 := by
  rcases inventory _ c with ⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩ <;>
    rw [h.1,h.2.1]

theorem coset_weight_eq (c : Family C) (e : Family E) (h : low C = low E) :
    countAt E 13 = countAt C 13 := by
  have t : countAt C 12 = countAt E 12 :=
    (coset_weight_card C 12).symm.trans
      ((congrArg (fun S : Set W => Nat.card S) h).trans (coset_weight_card E 12))
  have a := coset_pair_sum c
  have b := coset_pair_sum e
  omega

open scoped Classical in
theorem coset_weight (c : Family C) (n : ¬ ZeroCol C) :
    countAt C 13 = if Repeated C then 120 else if Bisect32.Triple C then 152 else 160 := by
  rcases inventory _ c with ⟨z,_⟩|⟨r,h⟩|⟨p,t,h⟩|⟨p,t,h⟩
  · exact (n z).elim
  · rw [ite_eq_left r,h.2.1]
  · rw [ite_eq_right ((projective_iff C).mp p).2,ite_eq_left t,h.2.1]
  · rw [ite_eq_right ((projective_iff C).mp p).2,ite_eq_right t,h.2.1]

open scoped Classical in
theorem coset_witness (c : Family C) (n : ¬ ZeroCol C)
    (e : Family E) (h : low C = low E) :
    ∃ w : W, w ∈ E ∧ w ∉ EvenPart C ∧ wt w = 13 := by
  have pos : 0 < countAt E 13 := by
    rw [coset_weight_eq c e h,coset_weight c n]
    split_ifs <;> decide
  obtain ⟨w,hw⟩ := has_weight pos
  refine ⟨w.val,w.property,fun k => ?_,hw⟩
  have p := ((span_low C c w.val).mp k).2
  omega

open scoped Classical in
theorem coset_distance (c : Family C) (n : ¬ ZeroCol C)
    (e : Family E) (h : low C = low E) (m : y ∈ E) (o : y ∉ EvenPart C) :
    distance (EvenPart C) y = 13 := by
  obtain ⟨w,a,b,t⟩ := coset_witness c n e h
  rw [← coset_insert_eq c n e h m o] at a
  obtain ⟨x,rfl⟩ := (insert_dichotomy a).resolve_left b
  exact le_antisymm ((distance_le _ _ x).trans_eq t) (coset_ge e h m o)

open scoped Classical in
theorem coset_exact (c : Family C) (n : ¬ ZeroCol C) (y : W) :
    distance (EvenPart C) y = 13 ↔
      Family (insertWord (EvenPart C) y) ∧
      low C = low (insertWord (EvenPart C) y) ∧ y ∉ EvenPart C :=
  ⟨fun d => (coset_iff c n y).mp d.ge,
   fun ⟨e,h,o⟩ => coset_distance c n e h (coset_insert_mem _ _) o⟩

open scoped Classical in
theorem coset_radius (c : Family C) (n : ¬ ZeroCol C) :
    (∀ y : W, distance (EvenPart C) y ≤ 13) ∧
    ∃ y : W, distance (EvenPart C) y = 13 := by
  constructor
  · intro y
    by_cases d : 13 ≤ distance (EvenPart C) y
    · exact ((coset_exact c n y).mpr ((coset_iff c n y).mp d)).le
    omega
  obtain ⟨w,a,b,_⟩ := coset_witness c n c rfl
  exact ⟨w,coset_distance c n c rfl a b⟩

open scoped Classical in
theorem coset_zero (c : Family C) (z : ZeroCol C) :
    EvenPart C = C ∧ (∀ y : W, distance (EvenPart C) y ≤ 12) ∧
      distance (EvenPart C) ones = 12 := by
  have eq : EvenPart C = C := span_low_zero _ c z
  rw [eq]
  obtain ⟨a,b⟩ := Bisect32.radius C c
  rw [ite_eq_left z] at b
  exact ⟨rfl,fun y => (a y).trans_eq b,b⟩

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
