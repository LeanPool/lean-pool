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

public import LeanPool.ShortBinaryCodes.Tail32Centers
import Mathlib.Data.Fintype.Option

/-! A product parametrization records every centre exactly once, with a
separate label for the all-one coset and each uncovered coordinate. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32 Mass32
noncomputable section

/-- An optional missed position labelling a translate of the all-ones coset. -/
abbrev Label (C : Space 32) := Option {i : Fin 32 // uncovered C i}

/-- The zero vector for the first label or a unit vector at the chosen position. -/
def offset (C : Space 32) : Label C → W
  | none => 0
  | some i => unit i.val

open scoped Classical in
theorem offset_inj (C : Space 32) : Function.Injective (offset C) := by
  rintro (_|i) (_|j) he
  · rfl
  · have t := congrFun he j.val
    change 0 = unit j.val j.val at t
    rw [unit_self] at t
    exact (zero_ne_one t).elim
  · have t := congrFun he i.val
    change unit i.val i.val = 0 at t
    rw [unit_self] at t
    exact (one_ne_zero t).elim
  · have e : i.val = j.val := by
      by_contra ne
      have t := congrFun he i.val
      change unit i.val i.val = unit j.val i.val at t
      rw [unit_self,unit_other ne] at t
      exact one_ne_zero t
    exact congrArg some (Subtype.ext e)

private theorem offset_weight (C : Space 32) (p q : Label C) :
    wt (offset C p + offset C q) ≤ 2 := by
  cases p with
  | none =>
    cases q with
    | none => simp [offset,wt]
    | some q => simp [offset]
  | some p =>
    cases q with
    | none => simp [offset]
    | some q =>
      have a := wt_add_unit_le (unit p.val) q.val
      rw [wt_unit] at a
      exact a

open scoped Classical in
/-- The minimum distance separates all the candidate cosets, including
the two distinct units at a pair of repeated positions. -/
theorem offset_unique {C : Space 32} (h : Family C) {p q : Label C} {x y : C}
    (he : x.val + offset C p = y.val + offset C q) : p = q ∧ x = y := by
  have a : y.val = x.val + offset C p + offset C q := by
    rw [he,add_assoc,Class32.cancelFun,add_zero]
  have b : x.val + y.val = offset C p + offset C q := by
    rw [a,← add_assoc,← add_assoc,Class32.cancelFun,zero_add]
  have z : x+y = 0 := by
    by_contra ne
    have low := h.1 (x+y) ne
    change 12 ≤ wt (x.val + y.val) at low
    rw [b] at low
    have high := offset_weight C p q
    omega
  have xy : x = y := by
    have eq : x.val + y.val = 0 := congrArg (fun u : C => u.val) z
    apply Subtype.ext
    funext i
    exact (Class32.sumzero _ _).mp (congrFun eq i)
  rw [xy] at he
  exact ⟨offset_inj _ (add_left_cancel he),xy⟩

open scoped Classical in
theorem labelled_eleven (C : Space 32) (h : Family C) (t : Tail C) (nz : ¬ ZeroCol C)
    (y : W) : distance C y = 11 ↔ ∃ p : Label C, y + ones + offset C p ∈ C := by
  rw [distance_eq_eleven_iff C h t nz]
  constructor
  · rintro (a|⟨i,hi,a⟩)
    · exact ⟨none,by rwa [offset,add_zero]⟩
    · exact ⟨some ⟨i,hi⟩,a⟩
  · rintro ⟨_|i,a⟩
    · left
      rwa [offset,add_zero] at a
    · exact .inr ⟨i.val,i.property,a⟩

theorem center_bijection (C : Space 32) (h : Family C) (t : Tail C) (nz : ¬ ZeroCol C) :
    ∃ b : (Label C × C) ≃ {y : W // distance C y = 11},
      ∀ p x, (b (p,x)).val = x.val + offset C p + ones := by
  let f : Label C × C → {y : W // distance C y = 11} := fun u =>
    ⟨u.2.val + offset C u.1 + ones, by
      apply (labelled_eleven C h t nz _).mpr
      refine ⟨u.1,?_⟩
      rw [add_assoc _ ones ones,Class32.cancelFun,add_zero,add_assoc,Class32.cancelFun,add_zero]
      exact u.2.property⟩
  have inj : Function.Injective f := by
    rintro ⟨p,x⟩ ⟨q,y⟩ eq
    have e : x.val + offset C p + ones = y.val + offset C q + ones :=
      congrArg Subtype.val eq
    obtain ⟨a,b⟩ := offset_unique h (add_right_cancel e)
    exact Prod.ext a b
  have sur : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨p,hp⟩ := (labelled_eleven C h t nz y).mp hy
    refine ⟨(p,⟨_,hp⟩),Subtype.ext ?_⟩
    change y + ones + offset C p + offset C p + ones = y
    rw [add_assoc _ (offset C p) (offset C p),Class32.cancelFun,add_zero,
      add_assoc,Class32.cancelFun,add_zero]
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun _ _ => rfl⟩

theorem family_card (C : Space 32) (h : Family C) : Nat.card C = 1024 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),h.2.1,Nat.card_eq_fintype_card,ZMod.card]
  decide

open scoped Classical in
theorem eleven_card (C : Space 32) (h : Family C) (t : Tail C) (nz : ¬ ZeroCol C) :
    Nat.card {y : W // distance C y = 11} =
      (Nat.card {i : Fin 32 // uncovered C i} + 1) * 1024 := by
  obtain ⟨b,_⟩ := center_bijection C h t nz
  rw [← Nat.card_congr b,Nat.card_prod,family_card C h]
  unfold Label
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Nat.card_eq_fintype_card]

open scoped Classical in
theorem zero_centers (C : Space 32) (h : Family C) (hz : ZeroCol C) :
    Nat.card {y : W // distance C y = 12} = 1024 := by
  let e : C ≃ {y : W // distance C y = 12} := {
    toFun x := ⟨x.val + ones,(distance_eq_twelve_iff C h hz _).mpr (by
      rw [add_assoc,Class32.cancelFun,add_zero]
      exact x.property)⟩
    invFun y := ⟨y.val + ones,(distance_eq_twelve_iff C h hz _).mp y.property⟩
    left_inv x := by
      apply Subtype.ext
      change x.val + ones + ones = x.val
      rw [add_assoc,Class32.cancelFun,add_zero]
    right_inv y := by
      apply Subtype.ext
      change y.val + ones + ones = y.val
      rw [add_assoc,Class32.cancelFun,add_zero] }
  exact (Nat.card_congr e).symm.trans (family_card C h)

end
end LeanPool.ShortBinaryCodes.General.Bisect32
