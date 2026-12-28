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

public import LeanPool.ShortBinaryCodes.Hyper32MassTransfer
public import LeanPool.ShortBinaryCodes.Deep32

/-! A bijection between the distance-twelve cosets and the labelled parents. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Sharp32 Sep32 Sharp32.Orbit32 Group32
noncomputable section

open Mass32 Deep32

open scoped Classical in
/-- Over the binary field, all vectors outside C in a one-step extension
belong to the same coset of C. -/
theorem insert_mem {C : Space 32} {y : W} (hy : y ∉ C) (v : W) :
    y ∈ insertWord C v ↔ C.mkQ y = C.mkQ v := by
  constructor
  · intro h
    obtain ⟨a,ha,u,hu,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rcases Class32.bit b with rfl|rfl
    · rw [zero_smul,add_zero] at e
      exact (hy (e ▸ ha)).elim
    · rw [one_smul] at e
      have z : C.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero C).mpr ha
      rw [← e,map_add,z,zero_add]
  · intro e
    have d : y-v ∈ C := (Submodule.Quotient.eq C).mp e
    exact Submodule.mem_sup.mpr
      ⟨_,d,v,Submodule.mem_span_singleton_self _,sub_add_cancel _ _⟩

open scoped Classical in
theorem insert_full (C D : Space 32) (k : Module.finrank B C = 10)
    (m : Module.finrank B D = 11) (le : C ≤ D) {v : W} (hv : v ∈ D) (out : v ∉ C) :
    insertWord C v = D := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  · rw [insert_rank _ _ out,k,m]

open scoped Classical in
/-- For each actual quotient class the forward map adjoins any of its
representatives to C. No assumption on the occurrence of ones is made. -/
theorem parent_bijection (C : Space 32) (hd : far C) (hk : Module.finrank B C = 10) :
    ∃ e : {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ layer C y 12} ≃
      {D : Space 32 // far D ∧ Module.finrank B D = 11 ∧ C ≤ D},
      ∀ s y, C.mkQ y = s.val → (e s).val = insertWord C y := by
  let A := {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ layer C y 12}
  let T := {D : Space 32 // far D ∧ Module.finrank B D = 11 ∧ C ≤ D}
  choose rep eq hit using fun s : A => s.property
  have ge (s : A) : 12 ≤ distance C (rep s) :=
    le_of_eq ((layer_iff C _ 12).mp (hit s)).symm
  have out (s : A) := outside (ge s)
  let f : A → T := fun s => ⟨insertWord C (rep s),insert_far C hd _ (ge s),
    by rw [insert_rank _ _ (out s),hk],le_sup_left⟩
  have mem (s : A) : rep s ∈ (f s).val := (insert_mem (out s) _).mpr rfl
  have any_rep (s : A) (y : W) (hy : C.mkQ y = s.val) :
      (f s).val = insertWord C y := by
    have hm : rep s ∈ insertWord C y := (insert_mem (out s) y).mpr ((eq s).trans hy.symm)
    have inc : (f s).val ≤ insertWord C y :=
      sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm))
    have ny : y ∉ C := by
      intro h
      have e : C.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero C).mpr h
      exact out s ((Submodule.Quotient.mk_eq_zero C).mp ((eq s).trans (hy.symm.trans e)))
    exact Submodule.eq_of_le_of_finrank_eq inc
      (by rw [(f s).property.2.1,insert_rank _ _ ny,hk])
  have inj : Function.Injective f := by
    intro s t h
    have hs := mem s
    rw [h] at hs
    have same := (insert_mem (out s) (rep t)).mp hs
    exact Subtype.ext ((eq s).symm.trans (same.trans (eq t)))
  have sur : Function.Surjective f := by
    rintro ⟨D,hD,k,h⟩
    have ne : ¬ D ≤ C := by
      intro he
      rw [le_antisymm he h,hk] at k
      contradiction
    obtain ⟨y,hy,no⟩ : ∃ y, y ∈ D ∧ y ∉ C := by
      by_contra! g
      exact ne (fun {_} hv => g _ hv)
    have w : layer C y 12 := (layer_iff C y _).mpr
      (le_antisymm (bound C hd hk _) (far_of_parent h hD y hy no))
    let s : A := ⟨C.mkQ y,y,rfl,w⟩
    exact ⟨s,Subtype.ext ((any_rep s y rfl).trans (insert_full C D hk k h hy no))⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,any_rep⟩

open scoped Classical in
theorem layer_twelve (C : Space 32) (hd : far C) (hk : Module.finrank B C = 10) :
    Nat.card {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ layer C y 12} = parentCount C ∧
    Nat.card {y : W // layer C y 12} = parentCount C * 1024 := by
  obtain ⟨e,_⟩ := parent_bijection C hd hk
  have k : Nat.card C = 1024 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),hk,Nat.card_eq_fintype_card,ZMod.card]
    decide
  have m := Nat.card_congr e
  exact ⟨m,(class_card C 12).trans (congrArg₂ Nat.mul m k)⟩

theorem parent_unique (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10) :
    parentCount C = 1 :=
  (layer_twelve C (allowed_far C hw) hk).1.symm.trans (deepest_count C hw hk).2

end
end LeanPool.ShortBinaryCodes.General.Hyper32
