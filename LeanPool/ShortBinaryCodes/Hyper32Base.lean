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

public import LeanPool.ShortBinaryCodes.Hyper32Defs

/-! The pivot construction gives a hyperplane for every nonzero quotient coordinate. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32

open scoped Classical in
theorem row_axis (r : Rows) (t : Point) (k i : Fin 10) :
    row (axis r t k) 0 i = if i = k then ones else r i.succ + t i • r k.succ := by
  simp [axis,row]

open scoped Classical in
theorem one_cut (r : Rows) (t : Point) (k : Fin 10) : ones ∈ cut r t k := by
  have h := row_mem (axis r t k) 0 k
  rwa [row_axis,ite_eq_left rfl] at h

open scoped Classical in
theorem cut_rank (r : Rows) (hr : Good r) (t : Point) (k : Fin 10) :
    cut r t k ≤ parent r ∧ Module.finrank B (cut r t k) = 10 := by
  let C := cut r t k
  have sub : C ≤ parent r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [row_axis]
    split
    · exact hr.2.1.1
    · exact (parent r).add_mem (parent_mem r _) ((parent r).smul_mem _ (parent_mem r _))
  have kdim : Module.finrank B C ≤ Fintype.card (Fin 10) :=
    finrank_range_le_card (R := B) (row (axis r t k) 0)
  rw [Fintype.card_fin] at kdim
  have eq : insertWord C (r k.succ) = parent r := by
    refine le_antisymm (sup_le sub (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (parent_mem r _)))) ?_
    let E := insertWord C (r k.succ)
    have le : C ≤ E := le_sup_left
    have mem : r k.succ ∈ E := (show Submodule.span B {r k.succ} ≤ E from le_sup_right)
      (Submodule.mem_span_singleton_self _)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => rw [hr.1]; exact le (one_cut r t k)
    | succ i =>
      by_cases h : i = k
      · subst i; exact mem
      · have a := le (row_mem (axis r t k) 0 i)
        rw [row_axis,ite_eq_right h] at a
        have b := E.sub_mem a (E.smul_mem (t i) mem)
        rwa [add_sub_cancel_right] at b
  have out : r k.succ ∉ C := by
    intro h
    have hs : Submodule.span B {r k.succ} ≤ C :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
    have same : C = parent r := (sup_eq_left.mpr hs).symm.trans eq
    rw [same,hr.2.2] at kdim
    omega
  have dim := insert_rank C (r k.succ) out
  rw [eq,hr.2.2] at dim
  exact ⟨sub,Nat.succ.inj dim.symm⟩

theorem from_mark (r : Rows) (hr : Good r) {C : Space 32} {t : Point} (k : Fin 10)
    (hk : t k = 1) (m : Mark r t C) : cut r t k = C := by
  obtain ⟨kc,ho,v,hv⟩ := m
  apply Submodule.eq_of_le_of_finrank_eq _ ((cut_rank r hr t k).2.trans kc.symm)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [row_axis]
  split
  · exact ho
  · have h := hv k
    rw [hk,one_smul] at h
    have d := C.add_mem (hv i) (C.smul_mem (t i) h)
    rw [smul_add,add_add_add_comm, cancelFun,add_zero] at d
    exact d

open scoped Classical in
theorem nonzero_mark (r : Rows) (hr : Good r) {C : Space 32} {t : Point}
    (m : Mark r t C) : t ≠ 0 := by
  rintro rfl
  obtain ⟨kc,ho,v,hv⟩ := m
  have sub : parent r ≤ C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => rw [hr.1]; exact ho
    | succ i =>
      have hi := hv i
      rw [Pi.zero_apply,zero_smul,add_zero] at hi
      exact hi
  have := Submodule.finrank_mono sub
  rw [hr.2.2,kc] at this
  omega

open scoped Classical in
theorem exists_mark (r : Rows) (hr : Good r) {C : Space 32}
    (sub : C ≤ parent r) (kc : Module.finrank B C = 10) (ho : ones ∈ C) :
    ∃ t, Mark r t C := by
  have h : ¬ parent r ≤ C := by
    intro hc
    have a := Submodule.finrank_mono hc
    rw [hr.2.2,kc] at a
    omega
  obtain ⟨v,hv,hout⟩ : ∃ v, v ∈ parent r ∧ v ∉ C := by
    by_contra! g
    exact h (fun {_} hw => g _ hw)
  have e : insertWord C v = parent r := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    · rw [insert_rank _ _ hout,kc,hr.2.2]
  have each (i : Fin 10) : ∃ c : B, r i.succ + c • v ∈ C := by
    have hv' : r i.succ ∈ insertWord C v := e.symm ▸ parent_mem r i.succ
    obtain ⟨w,hw,u,hu,he⟩ := Submodule.mem_sup.mp hv'
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨a,by rw [← he,add_assoc,cancelFun,add_zero]; exact hw⟩
  choose t ht using each
  exact ⟨t,kc,ho,v,ht⟩

end
end LeanPool.ShortBinaryCodes.General.Hyper32
