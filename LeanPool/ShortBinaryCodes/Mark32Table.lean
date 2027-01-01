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

public import LeanPool.ShortBinaryCodes.Mark32Paired

/-! Four weight distributions for twenty equivalence classes. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

open scoped Classical in
/-- The six weight frequencies prescribed by the orbit index. -/
def Table (C : Space 32) (i : Tag) : Prop :=
  if i = 0 then Counts C 310 0 527 0 186 0
  else if i = 3 then Counts C 190 120 255 272 66 120
  else if paired i then Counts C 158 152 255 272 98 88
  else Counts C 150 160 271 256 90 96

theorem model_zero (e : Bool) : model e 0 = Mark32.base e := by
  have h : ∀ e : Bool, insertColumn (rows e) (enc (sample 0)) = rows e := by
    decide +kernel
  unfold model liftCode marked
  rw [h]

open scoped Classical in
theorem zero_counts (e : Bool) : Counts (model e 0) 310 0 527 0 186 0 := by
  rw [model_zero]
  obtain ⟨h,k⟩ := base_spec e
  have p := (zeros_pos_iff _).mpr ⟨0,base_zero e⟩
  obtain ⟨_,a,b,c⟩ := (spectrum _ h k).resolve_left (fun g => p.ne' g.1)
  have z (t : ℕ) (ht : t%2 = 1) : countAt (Mark32.base e) t = 0 := by
    unfold countAt
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have em := (Finset.mem_filter.mp hx).2
    have g := parity_of_allowed h x.val x.property
    omega
  exact ⟨a,z 13 rfl,b,z 17 rfl,c,z 21 rfl⟩

theorem model_eq (e : Bool) (i : Tag) :
    model e i = extended (Mark32.base e) (index e i) :=
  (extended_form _ (base_spec e).2 _).symm

open scoped Classical in
theorem model_table (e : Bool) (i : Tag) : Table (model e i) i := by
  unfold Table
  by_cases g : i = 0
  · rw [ite_eq_left g,g]
    exact zero_counts e
  rw [ite_eq_right g]
  have v := coefficients (base_spec e).1 (base_spec e).2 (base_zero e)
    (index e i) (fun u => g ((bit_zero e i).mp u))
  rw [← model_eq,index_single e i g,index_double] at v
  rcases v with ⟨r,q⟩|⟨n,p,q⟩|⟨n,p,q⟩
  · rw [ite_eq_left r]
    exact q
  · rw [ite_eq_right n,ite_eq_left p]
    exact q
  · rw [ite_eq_right n,ite_eq_right p]
    exact q

open scoped Classical in
theorem distribution_congr {C E : Space 32} (h : Equivalent C E) (t : ℕ) :
    countAt C t = countAt E t := by
  obtain ⟨p,hp⟩ := h
  let q : C ≃ E := {
    toFun := fun x => ⟨pull p x.val, (hp _).mp x.property⟩
    invFun := fun x => ⟨(pull p).symm x.val,(hp _).mpr (by
      change pull p ((pull p).symm x.val) ∈ E
      rw [LinearEquiv.apply_symm_apply]
      exact x.property)⟩
    left_inv := fun x => Subtype.ext ((pull p).symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext ((pull p).apply_symm_apply x.val) }
  let : Fintype C := Fintype.ofFinite C
  let : Fintype E := Fintype.ofFinite E
  have qwt (x : C) : bin t (q x).val = bin t x.val := by
    unfold bin
    rw [show wt (q x).val = wt x.val from pull_weight p _]
  have b := Equiv.sum_comp q (fun y => bin t y.val)
  simp only [qwt,bin_sum] at b
  exact_mod_cast b

theorem transfer {C E : Space 32} (h : Equivalent C E) (i : Tag) :
    Table C i ↔ Table E i := by
  simp only [Table, Counts, distribution_congr h]

open scoped Classical in
theorem all_weights (C : Space 32) (h : Family C) (w : W) (hw : w ∈ C) :
    wt w = 0 ∨ wt w = 12 ∨ wt w = 13 ∨ wt w = 16 ∨ wt w = 17 ∨
    wt w = 20 ∨ wt w = 21 := by
  obtain ⟨i,hi⟩ := h.2.2
  let x : C.map (clear i) := ⟨_,w,hw,rfl⟩
  have p : wt x.val = wt (puncture i w) := wt_clear i w
  by_cases hx : x = 0
  · have a : clear i w = clear i 0 := by
      rw [map_zero]
      exact congrArg Subtype.val hx
    have t := clear_inj _ h.1 i w hw 0 C.zero_mem a
    simp [t,wt]
  have a := allowed_clear _ h.1 h.2.1 i hi x hx
  have v := wt_puncture i w
  split at v <;> omega

end
end LeanPool.ShortBinaryCodes.General.Bisect32
