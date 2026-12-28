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

public import LeanPool.ShortBinaryCodes.Hyper32MassFlags
public import LeanPool.ShortBinaryCodes.Hyper32Base

/-! The nonzero quotient-coordinate vectors count all hyperplanes through the constant. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Sharp32 Sep32 Sharp32.Orbit32 Group32
noncomputable section

open scoped Classical in
/-- Quotient bits can be read off by testing each row for membership. -/
def signature (r : Rows) (C : Space 32) : Point :=
  fun i => if r i.succ ∈ C then 0 else 1

open scoped Classical in
theorem mark_unique (r : Rows) (hr : Good r) {t : Point} {C : Space 32}
    (m : Mark r t C) : signature r C = t := by
  obtain ⟨hk,ho,v,hv⟩ := m
  have out : v ∉ C := by
    intro h
    have m0 : Mark r 0 C := by
      refine ⟨hk,ho,v,fun i => ?_⟩
      have d := C.sub_mem (hv i) (C.smul_mem (t i) h)
      rw [add_sub_cancel_right] at d
      rw [Pi.zero_apply,zero_smul,add_zero]
      exact d
    exact nonzero_mark r hr m0 rfl
  funext i
  have hi := hv i
  unfold signature
  rcases Class32.bit (t i) with a|a
  · rw [a,zero_smul,add_zero] at hi
    rw [a]
    exact ite_eq_left hi
  · rw [a,one_smul] at hi
    rw [a]
    exact ite_eq_right fun h => out (by simpa only [add_sub_cancel_left] using C.sub_mem hi h)

open scoped Classical in
private theorem pivot {t : Point} (h : t ≠ 0) : ∃ k : Fin 10, t k = 1 := by
  by_contra! e
  apply h
  exact funext fun i => (Class32.bit (t i)).resolve_right (e i)

open scoped Classical in
theorem cut_mark (r : Rows) (hr : Good r) {t : Point} (k : Fin 10)
    (h : t k = 1) : Mark r t (cut r t k) := by
  refine ⟨(cut_rank r hr t k).2,one_cut _ _ _,r k.succ,fun i => ?_⟩
  by_cases e : i = k
  · rw [e,h,one_smul,Class32.cancelFun]
    exact (cut _ _ _).zero_mem
  · have hi := row_mem (axis r t k) 0 i
    rwa [row_axis,ite_eq_right e] at hi

open scoped Classical in
theorem signature_bijection (r : Rows) (hr : Good r) :
    ∃ e : {C : Space 32 // Member (parent r) C} ≃ {t : Point // t ≠ 0},
      ∀ C, (e C).val = signature r C.val := by
  let A := {C : Space 32 // Member (parent r) C}
  have marked (C : A) : Mark r (signature r C.val) C.val := by
    obtain ⟨t,h⟩ := exists_mark r hr C.property.1 C.property.2.1 C.property.2.2
    rwa [mark_unique r hr h]
  let f : A → {t : Point // t ≠ 0} := fun C =>
    ⟨signature r C.val,nonzero_mark r hr (marked C)⟩
  have inj : Function.Injective f := by
    intro X Y e
    have m : Mark r (f X).val Y.val := by rw [e];exact marked Y
    obtain ⟨k,hk⟩ := pivot (f X).property
    exact Subtype.ext ((from_mark r hr k hk (marked X)).symm.trans (from_mark r hr k hk m))
  have sur : Function.Surjective f := by
    rintro ⟨t,ht⟩
    obtain ⟨k,hk⟩ := pivot ht
    have b := cut_rank r hr t k
    exact ⟨⟨cut r t k,b.1,b.2,one_cut _ _ _⟩,
      Subtype.ext (mark_unique r hr (cut_mark r hr k hk))⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun _ => rfl⟩

open scoped Classical in
theorem count_internal (r : Rows) (hr : Good r) :
    Nat.card {C : Space 32 // Member (parent r) C} = 1023 := by
  obtain ⟨e,_⟩ := signature_bijection r hr
  have n : Nat.card Point = 1024 := by
    unfold Point B
    rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin]
    decide
  have split := Nat.card_congr (Equiv.sumCompl (fun t : Point => t ≠ 0))
  have singleton : Nat.card {t : Point // ¬ t ≠ 0} = 1 := by
    exact Nat.card_eq_one_iff_exists.mpr ⟨⟨0,fun h => h rfl⟩,
      fun x => Subtype.ext (not_not.mp x.property)⟩
  rw [Nat.card_sum,n,singleton] at split
  rw [Nat.card_congr e]
  omega

end
end LeanPool.ShortBinaryCodes.General.Hyper32
