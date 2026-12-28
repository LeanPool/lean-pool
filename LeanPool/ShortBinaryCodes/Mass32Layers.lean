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

public import LeanPool.ShortBinaryCodes.Mass32Parity

/-! Exact distribution of the ordinary Hamming distance to D.
The intersection hypothesis and odd covering bound remain explicit inputs.
All counts are of ambient vectors. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Mass32
open Finset
open Class32 (supp cancelFun)
noncomputable section

open scoped Classical in
private theorem tail_as_layer (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hodd : OddBound D)
    (j : ℕ) (hj : j = 7 ∨ j = 8) (y : Vec32) :
    tail D j y ↔ layer D y j := by
  obtain ⟨x,hx⟩ := cover_of_odd D hodd y
  have bound := (distance_le D y x).trans hx
  have par := distance_parity D hd hk y
  rw [tail,lower_iff,layer_iff]
  omega

open scoped Classical in
theorem seventh_layer (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hodd : OddBound D) :
    Nat.card {y : Vec32 // layer D y 7} = 842208 * 2048 := by
  have e := Nat.card_congr (Equiv.subtypeEquivRight (tail_as_layer D hd hk hodd 7 (.inl rfl)))
  exact e.symm.trans (odd_tail D hd hk)

open scoped Classical in
theorem eighth_layer (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hint : Intersections D) (hodd : OddBound D) :
    Nat.card {y : Vec32 // layer D y 8} = 320199 * 2048 := by
  have e := Nat.card_congr (Equiv.subtypeEquivRight (tail_as_layer D hd hk hodd 8 (.inr rfl)))
  exact e.symm.trans (even_tail D hd hk hint)

open scoped Classical in
theorem farthest (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hint : Intersections D) (hodd : OddBound D) :
    Nat.card {y : Vec32 // ∀ x : D, 8 ≤ wt (x.val+y)} = 320199 * 2048 := by
  have same (y : Vec32) : (∀ x : D, 8 ≤ wt (x.val+y)) ↔ layer D y 8 := by
    rw [lower_iff,layer_iff]
    obtain ⟨x,hx⟩ := cover_of_odd D hodd y
    exact ⟨fun h => le_antisymm ((distance_le D y x).trans hx) h,fun h => h.ge⟩
  exact (Nat.card_congr (Equiv.subtypeEquivRight same)).trans
    (eighth_layer D hd hk hint hodd)

open scoped Classical in
/-- The two hypotheses are expanded to make the proof boundary explicit. -/
theorem layers (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11)
    (hint : ∀ a : D, wt a.val = 12 →
      Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 6} = 180)
    (hodd : ∀ y : Class32.Word, wt y % 2 = 1 → ∃ x : D, wt (x.val + y) ≤ 7) :
    (∀ y : Class32.Word, ∃ x : D, wt (x.val+y) ≤ 8) ∧
    (∃ y : Class32.Word, ∀ x : D, 8 ≤ wt (x.val+y)) ∧
    (∀ j : ℕ, Nat.card {y : Class32.Word // layer D y j} = profile.getD j 0 * 2048) := by
  refine ⟨cover_of_odd D hodd,reaches_eight D hd hk hint,?_⟩
  intro j
  by_cases early : j ≤ 6
  · exact up_to_six D hd hk hint j early
  by_cases seven : j = 7
  · subst j; exact seventh_layer D hd hk hodd
  by_cases eight : j = 8
  · subst j; exact eighth_layer D hd hk hint hodd
  have over : 8 < j := by omega
  have beyond : profile.length ≤ j := by change 9 ≤ j; omega
  rw [layer_card,List.getD_eq_default _ _ beyond,zero_mul]
  apply sum_eq_zero
  intro y _
  obtain ⟨x,hx⟩ := cover_of_odd D hodd y
  exact ite_eq_right (ne_of_lt (lt_of_le_of_lt ((distance_le D y x).trans hx) over))

open scoped Classical in
/-- Every distance in the displayed range is achieved. -/
theorem reachable (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (hint : Intersections D) (hodd : OddBound D)
    (j : ℕ) : (∃ y : Vec32, layer D y j) ↔ j ≤ 8 := by
  constructor
  · rintro ⟨y,l,_⟩
    obtain ⟨x,hx⟩ := cover_of_odd D hodd y
    exact (l x).trans hx
  · intro hj
    have positive : 0 < Nat.card {y : Vec32 // layer D y j} := by
      rw [(layers D hd hk hint hodd).2.2]
      exact (by decide : ∀ i : Fin 9, 0 < profile.getD i.val 0 * 2048)
        ⟨j,Nat.lt_succ_of_le hj⟩
    obtain ⟨⟨y,hy⟩⟩ := (Nat.card_pos_iff.mp positive).1
    exact ⟨y,hy⟩

end
end LeanPool.ShortBinaryCodes.General.Mass32
