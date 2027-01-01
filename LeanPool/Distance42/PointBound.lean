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

public import LeanPool.Distance42.PointSets

/-! Excluding nine distinct nonzero points with pairwise parity over the binary field. -/
@[expose] public section
namespace PointGap
open Finset
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
local notation "D" => V →ₗ[ZMod 2] ZMod 2

open scoped Classical in
theorem four {B : Finset V} (h : Orthogonal B) (nz : ∀ x ∈ B, x ≠ (0 : V))
    (f : D) (hf : (part B f).Nonempty) : 4 ≤ (part B f).card := by
  have low := (h.part_bal f).small (fun x hx => nz x (support_sub B f hx)) hf
  obtain ⟨i,e⟩ := h.bal f
  omega

open scoped Classical in
theorem cuts {B : Finset V} (h : Orthogonal B) (nz : ∀ x ∈ B, x ≠ (0 : V))
    (odd : Odd B.card) (f : D) (hf : (part B f).Nonempty) :
    4 ≤ (part B f).card ∧ (part B f).card + 3 ≤ B.card := by
  refine ⟨four h nz f hf,?_⟩
  have eq := card_sdiff_add_card_eq_card (support_sub B f)
  have pos : (B \ part B f).Nonempty := by
    obtain ⟨m,hm⟩ := h.bal f
    obtain ⟨k,hk⟩ := odd
    apply card_pos.mp
    omega
  have lo := (h.bal.diff (h.part_bal f) (support_sub B f)).small
    (fun x hx => nz x (mem_sdiff.mp hx).1) pos
  omega

open scoped Classical in
theorem no_small_part {B C : Finset V} (h : Orthogonal B)
    (nz : ∀ x ∈ B, x ≠ (0 : V)) (sub : C ⊆ B) (bal : Balanced C) (le : C.card ≤ 6)
    (g : D) (i : part B g ⊆ C) (strict : (part B g).card < C.card) :
    ∀ x ∈ B, g x = 0 := by
  intro x hx
  refine (bit (g x)).resolve_right fun one => ?_
  have lo := four h nz g ⟨x,mem_filter.mpr ⟨hx,one⟩⟩
  have eq := card_sdiff_add_card_eq_card i
  have ne : (C \ part B g).Nonempty := card_pos.mp (by omega)
  have lo' := (bal.diff (h.part_bal g) i).small
    (fun y hy => nz y (sub (mem_sdiff.mp hy).1)) ne
  omega

open scoped Classical in
theorem four_slice [Finite V] {B S : Finset V} (h : Orthogonal B)
    (nz : ∀ x ∈ B, x ≠ (0 : V)) (nine : B.card = 9)
    (sub : S ⊆ B) (bal : Balanced S) (sz : S.card = 4) : False := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have le := card_erase_of_mem ha
  suffices B.card ≤ 8 by omega
  refine small_spanning B (S.erase a) (by omega) fun g hg => ?_
  have hs := bal.drop a g hg
  have i : part B g ⊆ B \ S := by
    intro x hx
    obtain ⟨xb,one⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨xb,fun xs => zero_ne_one ((hs x xs).symm.trans one)⟩
  have eq := card_sdiff_add_card_eq_card sub
  have le' := card_le_card i
  obtain ⟨j,hj⟩ := h.bal g
  exact no_small_part h nz (fun _ hy => (mem_sdiff.mp hy).1) (h.bal.diff bal sub)
    (by omega) g i (by omega)

open scoped Classical in
theorem six_slice [Finite V] {B S : Finset V} (h : Orthogonal B)
    (nz : ∀ x ∈ B, x ≠ (0 : V)) (nine : B.card = 9)
    (sub : S ⊆ B) (bal : Balanced S) (sz : S.card = 6) : False := by
  have eq := card_sdiff_add_card_eq_card sub
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (B \ S).card by omega)
  have le := card_erase_of_mem ha
  have b := card_insert_le x ((B \ S).erase a)
  suffices B.card ≤ 8 by omega
  refine small_spanning B (insert x ((B \ S).erase a)) (by omega) fun g hg => ?_
  have hx0 := hg x (mem_insert_self ..)
  have hc := (h.bal.diff bal sub).drop a g (fun y hy => hg y (mem_insert_of_mem hy))
  have i : part B g ⊆ S.erase x := by
    intro y hy
    obtain ⟨yb,one⟩ := mem_filter.mp hy
    refine mem_erase.mpr ⟨fun yx => ?_,?_⟩
    · subst y
      exact zero_ne_one (hx0.symm.trans one)
    · by_contra ys
      exact zero_ne_one ((hc y (mem_sdiff.mpr ⟨yb,ys⟩)).symm.trans one)
  have lt := card_le_card i
  rw [card_erase_of_mem hx] at lt
  exact no_small_part h nz sub bal (by omega) g
    (fun _ hy => (mem_erase.mp (i hy)).2) (by omega)

open scoped Classical in
theorem odd_gap [Finite V] (B : Finset V) (nz : ∀ x ∈ B, x ≠ (0 : V))
    (h : Orthogonal B) (odd : Odd B.card) : B.card = 7 ∨ 11 ≤ B.card := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by obtain ⟨_,_⟩ := odd; omega)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (nz x hx)
  have eq := cuts h nz odd f ⟨x,mem_filter.mpr ⟨hx,hf⟩⟩
  obtain ⟨m,hm⟩ := h.bal f
  obtain ⟨k,hk⟩ := odd
  by_contra bad
  have nine : B.card = 9 := by omega
  rcases (show (part B f).card = 4 ∨ (part B f).card = 6 by omega) with c|c
  · exact four_slice h nz nine (support_sub B f) (h.part_bal f) c
  · exact six_slice h nz nine (support_sub B f) (h.part_bal f) c

end PointGap
