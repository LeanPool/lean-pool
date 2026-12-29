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

public import LeanPool.ShortBinaryCodes.Hit32Defs
public import LeanPool.ShortBinaryCodes.Deep32
public import LeanPool.ShortBinaryCodes.Mass32Geometry

/-! Four-sets meeting every support of weight 20 and a pair of coset layers. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hit32
open Finset Sep32 Sharp32 Mass32 Deep32
open Class32 (supp cancelFun)
open Odd32 (I)
noncomputable section

open scoped Classical in
private theorem mono_of_pull {C E : Space 32} (p : Equiv.Perm I)
    (hmem : ∀ w : W, wt w = 20 → w ∈ C → pull p w ∈ E) :
    transversals E ≤ transversals C := by
  unfold transversals
  apply card_le_card_of_injOn (fun s => s.image p)
  · intro s hs
    obtain ⟨h4,h⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · rw [card_image_of_injective _ p.injective]
      exact (mem_powersetCard.mp h4).2
    · intro x hx
      obtain ⟨i,hi,ne⟩ := h ⟨pull p x.val,hmem x.val hx x.property⟩
        ((pull_weight p x.val).trans hx)
      exact ⟨p i,mem_image_of_mem p hi,ne⟩
  · intro s _ t _ h
    ext i
    have e : p i ∈ s.image p ↔ p i ∈ t.image p := iff_of_eq (congrArg (p i ∈ ·) h)
    simpa using e

/-- A permutation matching the weight-20 words preserves their four-set transversal count. -/
theorem invariant_weight_twenty {C E : Space 32} (p : Equiv.Perm I)
    (hmem : ∀ w : W, wt w = 20 → (w ∈ C ↔ pull p w ∈ E)) :
    transversals C = transversals E := by
  refine le_antisymm (mono_of_pull p.symm ?_) (mono_of_pull p fun w hw => (hmem w hw).mp)
  intro w hw he
  apply (hmem _ ((pull_weight p.symm w).trans hw)).mpr
  change pull p ((pull p).symm w) ∈ E
  rwa [LinearEquiv.apply_symm_apply]

/-- Coordinate equivalence preserves the number of hitting sets of size four. -/
theorem invariant {C E : Space 32} (he : Sharp32.Equivalent C E) :
    transversals C = transversals E := by
  obtain ⟨p,hp⟩ := he
  exact invariant_weight_twenty p fun w _ => hp w

open scoped Classical in
/-- The indicator word of a set of coordinates. -/
def word (s : Finset I) : W := fun i => if i ∈ s then 1 else 0

open scoped Classical in
theorem supp_word (s : Finset I) : supp (word s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [supp,word,h]

theorem word_supp (u : W) : word (supp u) = u := by
  funext i
  rcases Class32.bit (u i) with e | e <;> simp [word,supp,e]

open scoped Classical in
theorem wt_word (s : Finset I) : wt (word s) = s.card := congrArg card (supp_word s)

open scoped Classical in
private theorem shift_formula (x : W) (s : Finset I) :
    wt (x + (word s + ones)) + wt x + s.card = 32 + 2 * (supp x ∩ s).card := by
  have h := weight_identity x (word s)
  rw [supp_word,wt_word] at h
  have f := wt_flip (x + word s)
  rw [add_assoc] at f
  omega

open scoped Classical in
private theorem wt_values (C : Space 32) (hw : Allowed C) (x : C) :
    wt x.val = 0 ∨ wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20 := by
  by_cases h : x = 0
  · subst x
    exact .inl Class32.wt_zero
  exact .inr (hw x h)

open scoped Classical in
private theorem transversal_iff (C : Space 32) (hw : Allowed C)
    {s : Finset I} (hs : s.card = 4) :
    hits C s ↔ ∀ x : C, 10 ≤ wt (x.val + (word s + ones)) := by
  constructor
  · intro h x
    have e := shift_formula x.val s
    have w := wt_values C hw x
    by_cases t : wt x.val = 20
    · obtain ⟨i,hi,ne⟩ := h x t
      have p : 0 < (supp x.val ∩ s).card :=
        card_pos.mpr ⟨i,mem_inter.mpr ⟨by simp [supp,ne],hi⟩⟩
      omega
    omega
  · intro h x t
    have e := shift_formula x.val s
    have p : 0 < (supp x.val ∩ s).card := by
      have k := h x
      omega
    obtain ⟨i,hi⟩ := card_pos.mp p
    obtain ⟨hx,hsi⟩ := mem_inter.mp hi
    exact ⟨i,hsi,(mem_filter.mp hx).2⟩

open scoped Classical in
theorem word_layer (C : Space 32) (hd : far C) {s : Finset I} (hs : s.card = 4) :
    layer C (word s) 4 := by
  rw [layer_iff,← near_distance hd _ _ (by decide)]
  apply card_pos.mpr
  refine ⟨0,mem_near.mpr ?_⟩
  change wt (0 + word s) = _
  rw [zero_add,wt_word,hs]

open scoped Classical in
/-- Every four-set gives a distance-four class. Its flip is in layer ten
exactly when it meets every support of weight twenty. -/
theorem hits_iff (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10)
    {s : Finset I} (hs : s.card = 4) :
    hits C s ↔ layer C (word s + ones) 10 := by
  rw [transversal_iff C hw hs]
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  by_contra! hn
  have h12 : ∀ x : C, 12 ≤ wt (x.val + (word s + ones)) := by
    intro x
    have a := h x
    have b := hn x
    have c := wt_values C hw x
    have e := shift_formula x.val s
    omega
  have bad := ((deepest C hw hk).2.2 _).mp h12
  rw [add_assoc,cancelFun,add_zero] at bad
  have hh := (word_layer C (allowed_far C hw) hs).1 ⟨_,bad⟩
  change 4 ≤ wt (word s + word s) at hh
  rw [cancelFun,Class32.wt_zero] at hh
  contradiction

open scoped Classical in
private theorem unique_word {C : Space 32} (hd : far C) {s t : Finset I}
    (hs : s.card = 4) (ht : t.card = 4) (e : C.mkQ (word s) = C.mkQ (word t)) :
    s = t := by
  have hm : word s + word t ∈ C := by
    apply (Submodule.Quotient.mk_eq_zero C).mp
    change C.mkQ (word s + word t) = 0
    rw [map_add,e,← map_add,cancelFun,map_zero]
  have z : word s + word t = 0 := by
    by_contra h
    have l : 12 ≤ wt (word s + word t) :=
      hd ⟨_,hm⟩ (fun eq => h (congrArg Subtype.val eq))
    have b := weight_identity (word s) (word t)
    rw [wt_word,wt_word] at b
    omega
  have eq : word s = word t := by
    funext i
    exact (Class32.sumzero _ _).mp (congrFun z i)
  simpa only [supp_word] using congrArg supp eq

open scoped Classical in
/-- Counting actual quotient elements, once each, with both conditions
imposed on the same representative. -/
theorem joint_count (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {q : W ⧸ C // ∃ y : W, C.mkQ y = q ∧ layer C y 4 ∧ layer C (y + ones) 10} =
      transversals C := by
  let S := (powersetCard 4 (univ : Finset I)).filter (hits C)
  have size (s : S) : s.val.card = 4 :=
    (mem_powersetCard.mp (mem_filter.mp s.property).1).2
  let f : S → cells C (fun y => layer C y 4 ∧ layer C (y + ones) 10) :=
    fun s => ⟨C.mkQ (word s.val),word s.val,rfl,word_layer C (allowed_far C hw) (size s),
      (hits_iff C hw hk (size s)).mp (mem_filter.mp s.property).2⟩
  have inj : Function.Injective f := by
    intro s t he
    exact Subtype.ext (unique_word (allowed_far C hw) (size s) (size t)
      (congrArg Subtype.val he))
  have sur : Function.Surjective f := by
    rintro ⟨q,y,ey,hy,hy'⟩
    obtain ⟨x,hx⟩ := hy.2
    have s4 : (supp (x.val + y)).card = 4 := hx
    have hs : hits C (supp (x.val + y)) := by
      rw [hits_iff C hw hk s4,word_supp,add_assoc]
      exact shift_layer C _ _ x hy'
    refine ⟨⟨_,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,s4⟩,hs⟩⟩,Subtype.ext ?_⟩
    change C.mkQ (word (supp (x.val + y))) = q
    have e : C.mkQ x.val = 0 := (Submodule.Quotient.mk_eq_zero C).mpr x.property
    rw [word_supp,map_add,e,zero_add,ey]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm.trans
    (by rw [Nat.card_eq_fintype_card,Fintype.card_coe]; rfl)

end
end LeanPool.ShortBinaryCodes.General.Hit32
