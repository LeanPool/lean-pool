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

public import LeanPool.ShortBinaryCodes.Universal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Find a dependency on at most six positions, then shorten on
six positions for a loss of at most five dimensions. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Shorten
open Finset
noncomputable section

open scoped Classical in
/-- Sets of positions in a word of length 19. -/
abbrev Positions := Finset (Fin 19)

open scoped Classical in
theorem check6 (C : Space 19) (hk : Module.finrank (ZMod 2) C = 10) :
    ∃ (s : Positions) (i : Fin 19), s.card = 6 ∧ i ∈ s ∧
       ∀ x : C, (∀ j ∈ s.erase i, x.val j = 0) → x.val i = 0 := by
  let B : Positions := univ
  let L := B.powersetCard 2 ∪ B.powersetCard 3
  let bit (i : Fin 19) : C →ₗ[ZMod 2] ZMod 2 :=
    {toFun := fun x => x.val i
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl}
  let a (s : Positions) := ∑ i ∈ s, bit i
  have many : L.card = 1140 := by
    have dis : Disjoint (B.powersetCard 2) (B.powersetCard 3) := by
      apply disjoint_left.mpr
      intro t ht hu
      have := (mem_powersetCard.mp ht).2
      have := (mem_powersetCard.mp hu).2
      omega
    unfold L B
    rw [card_union_of_disjoint dis,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  let : Finite (C →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : C →ₗ[ZMod 2] ZMod 2 => (f : C → ZMod 2))
      (fun _ _ h => LinearMap.ext (congrFun h))
  let : Fintype (C →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  have small : Fintype.card (C →ₗ[ZMod 2] ZMod 2) < Fintype.card L := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),Module.finrank_linearMap_self,ZMod.card,hk,
      Fintype.card_coe,many]
    decide
  obtain ⟨t,u,hne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun s : L => a s.val) small
  have bound (s : L) : s.val.card ≤ 3 := by
    rcases mem_union.mp s.property with h|h <;> rw [(mem_powersetCard.mp h).2]; decide
  have oriented : ∃ (T U : L) (i : Fin 19), i ∈ T.val ∧ i ∉ U.val ∧ a T.val = a U.val := by
    by_cases h : t.val ⊆ u.val
    · have : ¬ u.val ⊆ t.val := fun e => hne (Subtype.ext (Subset.antisymm h e))
      obtain ⟨i,hi,hn⟩ := not_subset.mp this
      exact ⟨u,t,i,hi,hn,eq.symm⟩
    obtain ⟨i,hi,hn⟩ := not_subset.mp h
    exact ⟨t,u,i,hi,hn,eq⟩
  obtain ⟨T,U,i,hi,hn,he⟩ := oriented
  have upper : (T.val ∪ U.val).card ≤ 6 :=
    (card_union_le _ _).trans (Nat.add_le_add (bound T) (bound U))
  obtain ⟨S,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ _) upper (by simp)
  refine ⟨S,i,size,sub (mem_union_left _ hi),?_⟩
  intro x hx
  have p : (∑ j ∈ T.val, x.val j) = ∑ j ∈ U.val,x.val j := by
    have := DFunLike.congr_fun he x
    simpa only [a,LinearMap.sum_apply,bit, LinearMap.coe_mk, AddHom.coe_mk] using this
  have left : (∑ j ∈ T.val.erase i,x.val j) = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨hne',hj'⟩ := mem_erase.mp hj
    exact hx j (mem_erase.mpr ⟨hne',sub (mem_union_left _ hj')⟩)
  have right : (∑ j ∈ U.val,x.val j) = 0 := by
    apply sum_eq_zero
    intro j hj
    exact hx j (mem_erase.mpr ⟨fun e => hn (e ▸ hj),sub (mem_union_right _ hj)⟩)
  rw [← sum_erase_add _ _ hi,left,zero_add,right] at p
  exact p

open scoped Classical in
/-- The ambient code can be longer than the selected dependent set. Here
the two fixed lengths keep the reindexing in the statement transparent. -/
theorem shorter (C : Space 19) (he : ∀ x : C, 2 ∣ wt x.val)
    (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val) (hk : Module.finrank (ZMod 2) C = 10) :
    ∃ R : Space 13, (∀ y : R, 2 ∣ wt y.val) ∧
      (∀ y : R, y ≠ 0 → 6 ≤ wt y.val) ∧ 5 ≤ Module.finrank (ZMod 2) R := by
  obtain ⟨S,i,size,hi,check⟩ := check6 C hk
  let T := S.erase i
  let B := univ \ S
  have t : T.card = 5 := by unfold T; rw [card_erase_of_mem hi,size]
  have b : B.card = 13 := by simp [B,card_sdiff_of_subset (subset_univ S),size]
  let f : C →ₗ[ZMod 2] (T → ZMod 2) :=
    {toFun := fun x j => x.val j.val
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl}
  have rank : 5 ≤ Module.finrank (ZMod 2) f.ker := by
    have a := f.finrank_range_add_finrank_ker
    have e := f.range.finrank_le
    rw [Module.finrank_pi,Fintype.card_coe,t] at e
    omega
  have zero (x : f.ker) (j : Fin 19) (hj : j ∈ S) : x.val.val j = 0 := by
    have z (k : Fin 19) (h : k ∈ T) : x.val.val k = 0 :=
      congrFun (LinearMap.mem_ker.mp x.property) ⟨k,h⟩
    by_cases h : j = i
    · rw [h]
      exact check x.val z
    exact z j (mem_erase.mpr ⟨h,hj⟩)
  let e : Fin 13 ≃ B := (equivFinOfCardEq b).symm
  let g : f.ker →ₗ[ZMod 2] (Fin 13 → ZMod 2) :=
    {toFun := fun y j => y.val.val (e j).val
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl}
  have preserve (x : f.ker) : wt (g x) = wt x.val.val := by
    have aux : wt (g x) = ∑ j ∈ B, if x.val.val j ≠ 0 then 1 else 0 := by
      rw [wt,card_filter]
      exact (Fintype.sum_equiv e _ (fun j => if x.val.val j.val ≠ 0 then 1 else 0)
        (fun _ => rfl)).trans (sum_attach B (fun j => if x.val.val j ≠ 0 then 1 else 0))
    rw [aux,wt, card_filter]
    apply sum_subset (subset_univ _)
    intro j _ hj
    have hs : j ∈ S := by simpa [B] using hj
    simp [zero x j hs]
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra h
    have low := hd x.val (fun eq => h (Subtype.ext eq))
    rw [← preserve x,hx] at low
    simp [wt] at low
  refine ⟨g.range,?_,?_,by rw [LinearMap.finrank_range_of_inj inj];exact rank⟩
  · rintro ⟨_,x,rfl⟩
    change 2 ∣ wt (g x)
    rw [preserve]
    exact he x.val
  · rintro ⟨_,x,rfl⟩ hn
    change 6 ≤ wt (g x)
    rw [preserve]
    apply hd
    intro h
    exact hn (Subtype.ext (show g x = 0 by rw [show x = 0 from Subtype.ext h,map_zero]))

end
end LeanPool.ShortBinaryCodes.General.Shorten
