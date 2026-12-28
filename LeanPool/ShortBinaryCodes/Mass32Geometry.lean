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

public import LeanPool.ShortBinaryCodes.Mass32Defs

/-! Distinct neighbours at distance six have disjoint error supports.
Four such supports would sum to a forbidden codeword of weight 24. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Mass32
open Finset
open Class32 (supp cancelFun)
noncomputable section

open scoped Classical in
theorem weight_identity (u v : Vec32) :
    wt u + wt v = wt (u+v) + 2 * (supp u ∩ supp v).card := by
  have e : supp u ∩ supp v = (supp u).filter fun i => v i ≠ 0 := by
    ext i
    simp [supp]
  rw [e]
  simp only [wt,supp,card_filter,sum_filter,← sum_add_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  exact (by decide : ∀ a b : ZMod 2,
    (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) =
      (if a+b ≠ 0 then 1 else 0) + 2 * (if a ≠ 0 then (if b ≠ 0 then 1 else 0) else 0))
    (u i) (v i)

theorem add_both (u v y : Vec32) : (u+y) + (v+y) = u+v := by
  rw [add_add_add_comm,cancelFun,add_zero]

theorem weight_triangle (u v y : Vec32) : wt (u+v) ≤ wt (u+y) + wt (v+y) := by
  have e := weight_identity (u+y) (v+y)
  rw [add_both] at e
  omega

open scoped Classical in
theorem word_weights (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (x : D) :
    wt x.val = 0 ∨ wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20 ∨ wt x.val = 32 := by
  by_cases h : x = 0
  · subst x; exact .inl Class32.wt_zero
  by_cases ho : x.val = Sharp32.ones
  · rw [ho,Sharp32.wt_ones]; simp
  rcases (Parent32.forced D hd hk).2 x h ho with e | e | e <;> omega

open scoped Classical in
theorem apart {D : Space 32} (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    {x z : D} (ne : x ≠ z) : 12 ≤ wt (x.val+z.val) := by
  apply hd (x+z)
  intro h
  apply ne
  apply Subtype.ext
  funext i
  exact (Class32.sumzero _ _).mp (congrArg (fun v : D => v.val i) h)

open scoped Classical in
theorem near_distance {D : Space 32} (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (y : Vec32) (j : ℕ) (hj : j ≤ 6) :
    0 < (near D y j).card ↔ distance D y = j := by
  rw [card_pos,← layer_iff]
  constructor
  · rintro ⟨x,hx⟩
    have h := mem_near.mp hx
    refine ⟨?_,x,h⟩
    intro z
    by_cases eq : x = z
    · subst z; exact le_of_eq h.symm
    have k := (apart hd eq).trans (weight_triangle x.val z.val y)
    omega
  · rintro ⟨_,x,hx⟩
    exact ⟨x,mem_near.mpr hx⟩

open scoped Classical in
theorem unique_near {D : Space 32} (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (y : Vec32) (j : ℕ) (hj : j < 6) : (near D y j).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra ne
  have low := (apart hd ne).trans (weight_triangle _ _ y)
  rw [mem_near.mp ha,mem_near.mp hb] at low
  omega

open scoped Classical in
theorem disjoint_six {D : Space 32} (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    {y : Vec32} {a b : D} (ha : a ∈ near D y 6) (hb : b ∈ near D y 6) (ne : a ≠ b) :
    Disjoint (supp (a.val+y)) (supp (b.val+y)) := by
  have t := weight_identity (a.val+y) (b.val+y)
  rw [add_both,mem_near.mp ha,mem_near.mp hb] at t
  have p := apart hd ne
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

open scoped Classical in
theorem support_sum {u v : Vec32} (h : Disjoint (supp u) (supp v)) :
    supp (u+v) = supp u ∪ supp v := by
  ext i
  have no : u i ≠ 0 → v i ≠ 0 → False := fun hu hv =>
    disjoint_left.mp h (show i ∈ supp u by simp [supp,hu]) (by simp [supp,hv])
  by_cases hu : u i = 0
  · simp [supp,hu]
  have hv : v i = 0 := not_ne_iff.mp (no hu)
  simp [supp,hv]

open scoped Classical in
theorem at_most_three (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (y : Vec32) :
    (near D y 6).card ≤ 3 := by
  by_contra! high
  obtain ⟨a,ha,b,hb,c,hc,d,hd',hab,hac,had,hbc,hbd,hcd⟩ := three_lt_card.mp high
  have ab := disjoint_six hd ha hb hab
  have cd := disjoint_six hd hc hd' hcd
  have dis : Disjoint (supp (a.val+y) ∪ supp (b.val+y))
      (supp (c.val+y) ∪ supp (d.val+y)) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨disjoint_six hd ha hc hac,disjoint_six hd ha hd' had⟩,
       disjoint_union_right.mpr ⟨disjoint_six hd hb hc hbc,disjoint_six hd hb hd' hbd⟩⟩
  have e : wt (a+b+(c+d) : D).val = 24 := by
    change (supp ((a.val+b.val)+(c.val+d.val))).card = 24
    rw [← add_both a.val b.val y,← add_both c.val d.val y]
    have sd := dis
    rw [← support_sum ab,← support_sum cd] at sd
    rw [support_sum sd,support_sum ab,support_sum cd,
      card_union_of_disjoint dis,card_union_of_disjoint ab,card_union_of_disjoint cd]
    change wt (a.val+y) + wt (b.val+y) + (wt (c.val+y) + wt (d.val+y)) = 24
    rw [mem_near.mp ha,mem_near.mp hb,mem_near.mp hc,mem_near.mp hd']
  have w := word_weights D hd hk (a+b+(c+d))
  omega

end
end LeanPool.ShortBinaryCodes.General.Mass32
