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

public import LeanPool.ShortBinaryCodes.Short13
public import LeanPool.ShortBinaryCodes.ParentBound32
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Shortening and independence of up to four coordinate functionals
in an even binary code of length 17, dimension at least 8 and distance 6. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Base17
open Finset
noncomputable section

open scoped Classical in
/-- Shorten on S. The vanishing constraints on T already imply the
ones on S. Keep the fact that each word vanishing on S survives. -/
theorem shorten {n m : ℕ} (C : Space n)
    (he : ∀ x : C, 2 ∣ wt x.val)
    (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val)
    (S T : Finset (Fin n)) (hs : S.card + m = n) (sub : T ⊆ S)
    (check : ∀ x : C, (∀ j ∈ T, x.val j = 0) → ∀ j ∈ S, x.val j = 0) :
    ∃ R : Space m, (∀ y : R, 2 ∣ wt y.val) ∧
      (∀ y : R, y ≠ 0 → 6 ≤ wt y.val) ∧
      Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) R + T.card ∧
      ∀ x : C, (∀ j ∈ S, x.val j = 0) → ∃ y : R, wt y.val = wt x.val := by
  let B := univ \ S
  have b : B.card = m := by
    rw [show B = univ \ S from rfl,card_sdiff_of_subset (subset_univ S),
      card_univ,Fintype.card_fin]
    omega
  let f : C →ₗ[ZMod 2] (T → ZMod 2) :=
    {toFun := fun x j => x.val j.val
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl}
  have rank : Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) f.ker + T.card := by
    have a := f.finrank_range_add_finrank_ker
    have e := f.range.finrank_le
    rw [Module.finrank_pi,Fintype.card_coe] at e
    omega
  have zero (x : f.ker) : ∀ j ∈ S, x.val.val j = 0 := by
    apply check x.val
    exact fun j hj => congrFun (LinearMap.mem_ker.mp x.property) ⟨j,hj⟩
  let e : Fin m ≃ B := (equivFinOfCardEq b).symm
  let g : f.ker →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    {toFun := fun y j => y.val.val (e j).val
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl}
  have preserve (x : f.ker) : wt (g x) = wt x.val.val := by
    have aux : wt (g x) = ∑ j ∈ B, if x.val.val j ≠ 0 then 1 else 0 := by
      rw [wt,card_filter]
      exact (Fintype.sum_equiv e _ (fun j => if x.val.val j.val ≠ 0 then 1 else 0)
        (fun _ => rfl)).trans (sum_attach B (fun j => if x.val.val j ≠ 0 then 1 else 0))
    rw [aux,wt,card_filter]
    apply sum_subset (subset_univ _)
    intro j _ hj
    have h : j ∈ S := by simpa [B] using hj
    simp [zero x j h]
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra h
    have low := hd x.val (fun eq => h (Subtype.ext eq))
    rw [← preserve x,hx] at low
    simp [wt] at low
  refine ⟨g.range,?_,?_,by rw [LinearMap.finrank_range_of_inj inj]; exact rank,?_⟩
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
  · intro x hx
    have k : x ∈ f.ker := by
      apply LinearMap.mem_ker.mpr
      funext j
      exact hx j.val (sub j.property)
    let y : f.ker := ⟨x,k⟩
    exact ⟨⟨g y,y,rfl⟩,preserve y⟩

open scoped Classical in
private theorem limit (C : Space 17) (he : ∀ x : C, 2 ∣ wt x.val)
    (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val)
    (S T : Finset (Fin 17)) (hs : S.card = 4) (sub : T ⊆ S)
    (check : ∀ x : C, (∀ j ∈ T, x.val j = 0) → ∀ j ∈ S, x.val j = 0) :
    Module.finrank (ZMod 2) C ≤ 4 + T.card := by
  obtain ⟨R,re,rd,rk,_⟩ := shorten (m := 13) C he hd S T (by omega) sub check
  by_contra! big
  obtain ⟨E,subE,ek⟩ := Parent32.restrict (k := 5) R (by omega)
  refine Shorten.no_even_13 E (fun x => re ⟨x.val,subE x.property⟩) ?_ ek
  intro x hx
  apply rd ⟨x.val,subE x.property⟩
  intro h
  exact hx (Subtype.ext (congrArg (fun y : R => y.val) h))

open scoped Classical in
theorem rank_le (C : Space 17) (he : ∀ x : C, 2 ∣ wt x.val)
    (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val) :
    Module.finrank (ZMod 2) C ≤ 8 := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 17)))
    (show 4 ≤ (univ : Finset (Fin 17)).card by simp)
  have h := limit C he hd S S hs (Subset.refl _) (fun _ h => h)
  omega

open scoped Classical in
theorem independent (C : Space 17) (he : ∀ x : C, 2 ∣ wt x.val)
    (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val)
    (hk : 8 ≤ Module.finrank (ZMod 2) C)
    (A : Finset (Fin 17)) (lo : 0 < A.card) (hi : A.card ≤ 4) :
    ¬ ∀ x : C, (∑ j ∈ A, x.val j) = 0 := by
  intro bad
  obtain ⟨i,hiA⟩ := card_pos.mp lo
  obtain ⟨S,sub,_,hs⟩ := exists_subsuperset_card_eq (subset_univ _) hi (by simp)
  have hiS := sub hiA
  have check (x : C) (h : ∀ j ∈ S.erase i, x.val j = 0) : ∀ j ∈ S, x.val j = 0 := by
    intro j hj
    by_cases e : j = i
    · subst j
      have b := bad x
      have z : ∑ j ∈ A.erase i, x.val j = 0 := by
        apply sum_eq_zero
        intro l hl
        obtain ⟨ne,hA⟩ := mem_erase.mp hl
        exact h l (mem_erase.mpr ⟨ne,sub hA⟩)
      rw [← sum_erase_add _ _ hiA,z,zero_add] at b
      exact b
    exact h j (mem_erase.mpr ⟨e,hj⟩)
  have p := limit C he hd S (S.erase i) hs (erase_subset _ _) check
  rw [card_erase_of_mem hiS,hs] at p
  omega

end
end LeanPool.ShortBinaryCodes.General.Base17
