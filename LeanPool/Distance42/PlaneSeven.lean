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

public import LeanPool.Distance42.PlaneReduction

/-! At seven the central messages are the points of a Fano plane. -/
@[expose] public section
open Finset
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

namespace PointGap
open scoped Classical in
theorem full_seven [Finite V] (B : Finset V) (nz : ∀ x ∈ B, x ≠ (0 : V))
    (h : Orthogonal B) (b : B.card = 7) :
    ∃ W : Submodule (ZMod 2) V, Module.finrank (ZMod 2) W = 3 ∧
      ∀ x, x ∈ B ↔ x ∈ W ∧ x ≠ 0 := by
  let := Fintype.ofFinite V
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (nz x hx)
  have split := cuts h nz (show Odd B.card from ⟨3,by omega⟩) f
    ⟨x,mem_filter.mpr ⟨hx,hf⟩⟩
  have size : (part B f).card = 4 := by omega
  let C := (part B f).erase x
  have c : C.card ≤ 3 := by
    rw [show C = _ from rfl, card_erase_of_mem (show x ∈ part B f from mem_filter.mpr ⟨hx,hf⟩)]
    omega
  let W := Submodule.span (ZMod 2) (↑C : Set V)
  have inc (y) (hy : y ∈ B) : y ∈ W := by
    by_contra no
    obtain ⟨g,ne,bot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem no inferInstance
    have annih : ∀ v ∈ C, g v = 0 := by
      intro v vc
      have vw : v ∈ W := Submodule.subset_span (show v ∈ (↑C : Set V) from vc)
      have gv : g v ∈ W.map g := Submodule.mem_map_of_mem vw
      rwa [bot, Submodule.mem_bot] at gv
    have allf := (h.part_bal f).drop x g annih
    have sub : part B g ⊆ B \ part B f := by
      intro z hz
      obtain ⟨zb,one⟩ := mem_filter.mp hz
      exact mem_sdiff.mpr ⟨zb,fun zf => zero_ne_one ((allf z zf).symm.trans one)⟩
    have ub := card_le_card sub
    rw [card_sdiff_of_subset (support_sub B f)] at ub
    have lower := four h nz g ⟨y,mem_filter.mpr ⟨hy,(bit (g y)).resolve_left ne⟩⟩
    omega
  have rank : Module.finrank (ZMod 2) W ≤ 3 := by
    have u : Module.finrank (ZMod 2) W ≤ C.card := by
      simpa [W] using finrank_span_le_card (R := ZMod 2) (↑C : Set V)
    exact u.trans c
  let A := (univ : Finset V).filter fun y => y ∈ W
  have sub : insert 0 B ⊆ A := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hy with rfl|h'
    · exact W.zero_mem
    · exact inc y h'
  have sizeA : A.card = 2 ^ Module.finrank (ZMod 2) W := by
    dsimp [A]
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have sz : (insert 0 B).card = 8 := by
    rw [card_insert_of_notMem (fun e => nz 0 e rfl),b]
  have le : A.card ≤ 8 := sizeA.le.trans (Nat.pow_le_pow_right (by decide) rank)
  have eq := eq_of_subset_of_card_le sub (le.trans sz.ge)
  refine ⟨W,?_,?_⟩
  · apply Nat.pow_right_injective (a := 2) (by decide)
    exact sizeA.symm.trans (eq ▸ sz)
  · intro y
    refine ⟨fun hy => ⟨inc y hy,nz _ hy⟩,?_⟩
    rintro ⟨yw,y0⟩
    have ya : y ∈ A := mem_filter.mpr ⟨mem_univ _,yw⟩
    rw [← eq] at ya
    exact (mem_insert.mp ya).resolve_left y0
end PointGap

namespace FlatGap
variable [Fintype V]
open FlatMoments
open scoped Classical in
theorem fano (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)
    (t : count i 28 = 7) :
    ∃ W : Submodule (ZMod 2) V, Module.finrank (ZMod 2) W = 3 ∧
      ∀ x, weight i x = 24 ↔ x ∈ W ∧ x ≠ 0 := by
  have c : (centre i).card = 7 := by
    change count i 24 = 7
    have r := (moments i hv hn hw).2
    omega
  obtain ⟨L,hl,e⟩ := PointGap.full_seven _ (nz i) (orth i hv hw) c
  exact ⟨L,hl,fun x => by simpa [centre] using e x⟩

open scoped Classical in
theorem all_matched (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)
    (t : count i 28 = 7) (a : V →ₗ[ZMod 2] ZMod 2) (ha : FlatMoments.multiplicity i a = 2) :
    partialCount i a 24 = 3 ∧ partialCount i a 28 = 1 := by
  apply (incidence i hv hn hw a ha).resolve_left
  rintro ⟨five,_⟩
  have bal := (moments i hv hn hw).2
  change (centre i).card + 2 * count i 28 = 21 at bal
  have e := card_filter_add_card_filter_not (s := centre i) (fun x => a x = 1)
  have opp : ((centre i).filter fun x => ¬a x = 1).card = partialCount i a 24 := by
    have bit : ∀ z : ZMod 2, (¬z = 1) ↔ z = 0 := by decide
    simp only [bit, centre, filter_filter, partialCount]
  rw [opp,five] at e
  change (PointGap.part (centre i) a).card + 5 = _ at e
  have lo := PointGap.four (orth i hv hw) (nz i) a (card_pos.mp (by omega))
  omega
end FlatGap
