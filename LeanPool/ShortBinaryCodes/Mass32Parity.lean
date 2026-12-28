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

public import LeanPool.ShortBinaryCodes.Mass32Moments

/-! The two residual masses are exact without any covering assumption.
They only count lower bounds on distance. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Mass32
open Finset
open Class32 (supp cancelFun)
noncomputable section

open scoped Classical in
/-- The word supported at position zero, used to reverse parity. -/
private def unit : Vec32 := fun i => if i = 0 then 1 else 0

open scoped Classical in
private theorem unit_weight : wt unit = 1 := by
  change (supp unit).card = 1
  have e : supp unit = {0} := by
    ext i
    by_cases h : i = 0 <;> simp [supp,unit,h]
  rw [e,card_singleton]

private theorem toggle (y : Vec32) : wt (y+unit) % 2 = 0 ↔ wt y % 2 = 1 := by
  have e := weight_identity y unit
  rw [unit_weight] at e
  omega

open scoped Classical in
private theorem balance {A : Type} [Fintype A] (w : A → ℕ) (perm : A ≃ A)
    (shift : ∀ y : A, w (perm y) % 2 = 0 ↔ w y % 2 = 1)
    (n : Fintype.card A = 4294967296) :
    (∑ y : A, if w y % 2 = 0 then 1 else 0) = 2147483648 ∧
    (∑ y : A, if w y % 2 = 1 then 1 else 0) = 2147483648 := by
  have flip := Equiv.sum_comp perm
    (fun y => if w y % 2 = 0 then (1 : ℕ) else 0)
  simp only [shift] at flip
  have row (y : A) : (if w y % 2 = 0 then 1 else 0) +
      (if w y % 2 = 1 then 1 else 0) = 1 := by split_ifs <;> omega
  have tot := sum_congr (s₁ := univ) rfl (fun y _ => row y)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,n] at tot
  omega

open scoped Classical in
theorem cube_parity :
    (∑ y : Vec32, if wt y % 2 = 0 then 1 else 0) = 2147483648 ∧
    (∑ y : Vec32, if wt y % 2 = 1 then 1 else 0) = 2147483648 := by
  refine balance (A := Vec32) wt (Equiv.addRight unit) toggle ?_
  exact (Fintype.card_fun (α := Fin 32) (β := ZMod 2)).trans (by
    rw [ZMod.card,Fintype.card_fin]
    decide)

open scoped Classical in
theorem distance_parity (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (y : Vec32) :
    distance D y % 2 = wt y % 2 := by
  obtain ⟨x,hx⟩ := nearest D y
  have e := weight_identity x.val y
  have w := word_weights D hd hk x
  omega

theorem lower_iff (D : Space 32) (y : Vec32) (j : ℕ) :
    (∀ x : D, j ≤ wt (x.val+y)) ↔ j ≤ distance D y := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := nearest D y
    exact (h x).trans_eq hx
  · exact fun h x => h.trans (distance_le D y x)

/-- The joint tail of one parity, expressed in the original metric. -/
def tail (D : Space 32) (j : ℕ) (y : Vec32) : Prop :=
  wt y % 2 = j % 2 ∧ ∀ x : D, j ≤ wt (x.val+y)

open scoped Classical in
theorem tail_card (D : Space 32) (j : ℕ) :
    Nat.card {y : Vec32 // tail D j y} =
      ∑ y : Vec32, if wt y % 2 = j % 2 ∧ j ≤ distance D y then 1 else 0 := by
  rw [nat_card_eq_sum]
  apply sum_congr rfl
  intro y _
  exact if_congr (and_congr_right (fun _ => lower_iff D y j)) rfl rfl

open scoped Classical in
theorem up_to_six (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hint : Intersections D) (j : ℕ) (hj : j ≤ 6) :
    Nat.card {y : Vec32 // layer D y j} = profile.getD j 0 * 2048 := by
  by_cases he : j = 6
  · subst j
    exact sixth_layer D hd hk hint
  have hl : j < 6 := by omega
  have table : ∀ i : Fin 6, Nat.choose 32 i.val = profile.getD i.val 0 := by decide +kernel
  rw [small_layers D hd hk j hl,show Nat.choose 32 j = _ from table ⟨j,hl⟩]

open scoped Classical in
private theorem even_partition (j : ℕ) :
    (if j % 2 = 0 then 1 else 0) =
      (if j = 0 then 1 else 0) + (if j = 2 then 1 else 0) +
      (if j = 4 then 1 else 0) + (if j = 6 then 1 else 0) +
      (if j % 2 = 8 % 2 ∧ 8 ≤ j then 1 else 0) := by
  split_ifs <;> omega

open scoped Classical in
private theorem odd_partition (j : ℕ) :
    (if j % 2 = 1 then 1 else 0) =
      (if j = 1 then 1 else 0) + (if j = 3 then 1 else 0) + (if j = 5 then 1 else 0) +
      (if j % 2 = 7 % 2 ∧ 7 ≤ j then 1 else 0) := by
  split_ifs <;> omega

open scoped Classical in
/-- Among the even centres, the distance is at least eight at exactly
320199 · 2048 vectors. No odd covering estimate enters here. -/
theorem even_tail (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hint : Intersections D) :
    Nat.card {y : Vec32 // tail D 8 y} = 320199 * 2048 := by
  have e := sum_congr (s₁ := univ) rfl (fun y _ => even_partition (distance D y))
  simp only [distance_parity D hd hk,sum_add_distrib] at e
  rw [cube_parity.1,← layer_card,← layer_card,← layer_card,← layer_card,← tail_card] at e
  have h := up_to_six D hd hk hint
  rw [h 0 (by decide),h 2 (by decide),h 4 (by decide),h 6 (by decide)] at e
  have p : profile.getD 0 0 = 1 ∧ profile.getD 2 0 = 496 ∧
      profile.getD 4 0 = 35960 ∧ profile.getD 6 0 = 691920 := by decide
  omega

open scoped Classical in
/-- The odd residual mass uses only the first five nonzero shells. -/
theorem odd_tail (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {y : Vec32 // tail D 7 y} = 842208 * 2048 := by
  have e := sum_congr (s₁ := univ) rfl (fun y _ => odd_partition (distance D y))
  simp only [distance_parity D hd hk,sum_add_distrib] at e
  rw [cube_parity.2,← layer_card,← layer_card,← layer_card,← tail_card] at e
  have h := small_layers D hd hk
  rw [h 1 (by decide),h 3 (by decide),h 5 (by decide)] at e
  have p : Nat.choose 32 1 = 32 ∧ Nat.choose 32 3 = 4960 ∧
      Nat.choose 32 5 = 201376 := by decide +kernel
  omega

open scoped Classical in
theorem reaches_eight (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hint : Intersections D) :
    ∃ y : Vec32, ∀ x : D, 8 ≤ wt (x.val+y) := by
  have h : 0 < Nat.card {y : Vec32 // tail D 8 y} := by
    rw [even_tail D hd hk hint]
    decide
  obtain ⟨⟨y,hy⟩⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨y,hy.2⟩

open scoped Classical in
/-- Moving an even centre across one fixed edge reaches an odd centre. -/
theorem cover_of_odd (D : Space 32) (hodd : OddBound D) :
    ∀ y : Vec32, ∃ x : D, wt (x.val+y) ≤ 8 := by
  intro y
  by_cases odd : wt y % 2 = 1
  · obtain ⟨x,hx⟩ := hodd y odd
    exact ⟨x,by omega⟩
  have e := toggle y
  obtain ⟨x,hx⟩ := hodd (y+unit) (by omega)
  have t' := weight_identity (x.val+(y+unit)) unit
  have cancel : x.val+(y+unit)+unit = x.val+y := by rw [add_assoc,add_assoc,cancelFun,add_zero]
  rw [cancel,unit_weight] at t'
  exact ⟨x,by omega⟩

end
end LeanPool.ShortBinaryCodes.General.Mass32
