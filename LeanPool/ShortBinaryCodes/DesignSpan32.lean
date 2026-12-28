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

public import LeanPool.ShortBinaryCodes.Design32
import all LeanPool.ShortBinaryCodes.Design32

/-!
# Sums of two minimum words in a binary [32,11,12] code

The two-design fixes the number of ordered decompositions of each word
of weight 16. Complementation and the intersection numbers give the
corresponding counts for weights 12 and 20. The all-ones word is then
a sum of three minimum words.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Design32
open Finset Sharp32
open Class32 (supp cancelFun)
noncomputable section

open scoped Classical in
/-- For a word of weight 12 the second summand has weight 12 precisely
when the first summand meets its support in six coordinates. -/
theorem split12_count (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (w : D) (hw : wt w.val = 12) :
    Nat.card {x : D // wt x.val = 12 ∧ wt (x.val + w.val) = 12} = 180 := by
  refine (Nat.card_congr (Equiv.subtypeEquivRight ?_)).trans (intersections D hd hk w hw)
  intro x
  have e := weight_add x w
  rw [inter_comm] at e
  change wt x.val + wt w.val =
    wt (x.val + w.val) + 2 * (supp w.val ∩ supp x.val).card at e
  omega

open scoped Classical in
/-- For a weight-16 word the possible overlaps are 4, 6 and 8.
The polynomial (m-4)(m-6) singles out the last one with value 8. -/
theorem split16_count (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (w : D) (hw : wt w.val = 16) :
    Nat.card {x : D // wt x.val = 12 ∧ wt (x.val + w.val) = 12} = 120 := by
  have he := Parent32.forced D hd hk
  let m (x : D) := (supp w.val ∩ supp x.val).card
  have row (x : D) (hx : x ∈ blocks D) :
      m x ^ 2 + 24 = 10 * m x + 8 * (if wt (x.val + w.val) = 12 then 1 else 0) := by
    have h12 := mem_blocks.mp hx
    have e := weight_add x w
    rw [inter_comm, hw, h12] at e
    change 12 + 16 = wt (x.val + w.val) + 2 * m x at e
    have hn : x + w ≠ 0 := by
      intro h
      have hh : w + w = (0 : D) := Subtype.ext (cancelFun w.val)
      have heq : x = w := add_right_cancel (h.trans hh.symm)
      rw [heq,hw] at h12
      contradiction
    have ho : (x + w).val ≠ ones := by
      intro h
      have e1 : x.val + w.val = ones := h
      rw [e1,wt_ones] at e
      omega
    have vals : wt (x.val + w.val) = 12 ∨ wt (x.val + w.val) = 16 ∨
        wt (x.val + w.val) = 20 := he.2 _ hn ho
    rcases vals with r|r|r
    · have hm : m x = 8 := by omega
      simp [r,hm]
    · have hm : m x = 6 := by omega
      simp [r,hm]
    · have hm : m x = 4 := by omega
      simp [r,hm]
  have h1 : (∑ x ∈ blocks D, m x) = 2976 := by
    have h := first_moment D he hk (supp w.val)
    rw [show (supp w.val).card = 16 from hw] at h
    exact h
  have h2 : (∑ x ∈ blocks D, m x ^ 2) = 18816 := by
    have h := second_moment D he hk (supp w.val)
    rw [show (supp w.val).card = 16 from hw] at h
    exact h
  have total := sum_congr (s₁ := blocks D) rfl row
  simp only [sum_add_distrib, ← mul_sum, h1, h2, sum_const, smul_eq_mul,
    block_size D he hk] at total
  rw [block_count]
  omega

open scoped Classical in
/-- Complement a weight-20 word and use the intersection number two. -/
theorem split20_count (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (w : D) (hw : wt w.val = 20) :
    Nat.card {x : D // wt x.val = 12 ∧ wt (x.val + w.val) = 12} = 60 := by
  have he := Parent32.forced D hd hk
  let v : D := w + ⟨ones,he.1⟩
  have hv : wt v.val = 12 := by
    change wt (w.val + ones) = 12
    have h := wt_flip w.val
    omega
  refine (Nat.card_congr (Equiv.subtypeEquivRight ?_)).trans
    (intersection_numbers D hd hk v hv).1
  intro x
  have e := weight_add v x
  have h : (v + x).val = x.val + w.val + ones := by
    change w.val + ones + x.val = x.val + w.val + ones
    ac_rfl
  rw [h, hv] at e
  have q := wt_flip (x.val + w.val)
  omega

private theorem split_of_positive {D : Space 32} {w : D}
    (h : 0 < Nat.card {x : D // wt x.val = 12 ∧ wt (x.val + w.val) = 12}) :
    ∃ x : D, wt x.val = 12 ∧ wt (x.val + w.val) = 12 := by
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨x.val,x.property⟩

open scoped Classical in
theorem split16 (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (w : D) (hw : wt w.val = 16) :
    ∃ x : D, wt x.val = 12 ∧ wt (x.val + w.val) = 12 := by
  apply split_of_positive
  rw [split16_count D hd hk w hw]
  decide

open scoped Classical in
theorem split20 (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (w : D) (hw : wt w.val = 20) :
    ∃ x : D, wt x.val = 12 ∧ wt (x.val + w.val) = 12 := by
  apply split_of_positive
  rw [split20_count D hd hk w hw]
  decide

open scoped Classical in
/-- All minimum words together span the original code. -/
theorem span_minimum (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Submodule.span (ZMod 2) {w : Class32.Word | w ∈ D ∧ wt w = 12} = D := by
  have he := Parent32.forced D hd hk
  let S := Submodule.span (ZMod 2) {w : Class32.Word | w ∈ D ∧ wt w = 12}
  have minimum (x : D) (hx : wt x.val = 12) : x.val ∈ S :=
    Submodule.subset_span ⟨x.property,hx⟩
  have two (w : D) (h : ∃ x : D, wt x.val = 12 ∧ wt (x.val + w.val) = 12) :
      w.val ∈ S := by
    obtain ⟨x,hx,hxw⟩ := h
    have u := S.add_mem (minimum x hx) (minimum (x+w) hxw)
    change x.val + (x.val + w.val) ∈ S at u
    rwa [← add_assoc, cancelFun, zero_add] at u
  have all : ones ∈ S := by
    have pos : 0 < (blocks D).card := by rw [block_size D he hk]; decide
    obtain ⟨x,hx⟩ := card_pos.mp pos
    have h12 := mem_blocks.mp hx
    let v : D := x + ⟨ones,he.1⟩
    have hv : wt v.val = 20 := by
      change wt (x.val + ones) = 20
      have h := wt_flip x.val
      omega
    have u := S.add_mem (minimum x h12) (two v (split20 D hd hk v hv))
    change x.val + (x.val + ones) ∈ S at u
    rwa [← add_assoc, cancelFun, zero_add] at u
  refine le_antisymm (Submodule.span_le.mpr fun _ h => h.1) ?_
  intro y hy
  let w : D := ⟨y,hy⟩
  change w.val ∈ S
  by_cases h0 : w = 0
  · rw [h0]
    exact S.zero_mem
  by_cases h1 : w.val = ones
  · rwa [h1]
  rcases he.2 w h0 h1 with h|h|h
  · exact minimum w h
  · exact two w (split16 D hd hk w h)
  · exact two w (split20 D hd hk w h)

end
end LeanPool.ShortBinaryCodes.General.Design32
