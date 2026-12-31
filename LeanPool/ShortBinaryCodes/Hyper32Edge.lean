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

public import LeanPool.ShortBinaryCodes.Hyper32Class
public import LeanPool.ShortBinaryCodes.Hyper32Sample5

/-! The weight enumerator alone does not decide extendibility. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32

open Hit32 (transversals invariant)

open scoped Classical in
/-- Extendible distance-twelve codes containing the constant are
doubly even, including when the columns are not all distinct. -/
theorem with_one (C : Space 32) (h : Eligible C) (ho : ones ∈ C) : ExtendedAllowed C := by
  obtain ⟨_,_,D,hd,kd,le⟩ := h
  refine ⟨ho,?_⟩
  intro x hx hn
  exact (Parent32.forced D hd kd).2 ⟨x.val,le x.property⟩
    (fun e => hx (Subtype.ext (congrArg (fun y : D => y.val) e))) hn

open scoped Classical in
theorem missing : ¬ Liftable Sample5.edge := by
  intro h
  obtain ⟨i,hi⟩ := nine_exists _ ⟨Sample5.profile.1,Sample5.profile.2.1,h⟩
  have e := invariant hi
  rw [Sample5.answer,nine_score] at e
  exact (show ∀ i : Fin 9, 272 ≠ score i by decide +kernel) i e

/-- The dimension, weight restrictions and counts shared by the two boundary examples. -/
def commonProfile (C : Space 32) : Prop :=
  Module.finrank B C = 10 ∧ ExtendedAllowed C ∧
    countAt C 12 = 240 ∧ countAt C 16 = 542 ∧ countAt C 20 = 240

open scoped Classical in
theorem common_counts (C : Space 32) (h : commonProfile C)
    (t : ℕ) (ht : t ≠ 12 ∧ t ≠ 16 ∧ t ≠ 20) :
    countAt C t = if t = 0 ∨ t = 32 then 1 else 0 := by
  let : Fintype C := Fintype.ofFinite _
  let a : C := ⟨ones,h.2.1.1⟩
  let S := univ.filter fun x : C => wt x.val = t
  have mem (x : C) : x ∈ S ↔ wt x.val = t := by simp [S]
  have two (x : C) (hx : x ∈ S) : x = 0 ∨ x = a := by
    by_contra! hh
    have w := h.2.1.2 x hh.1 (fun e => hh.2 (Subtype.ext e))
    have := (mem x).mp hx
    omega
  have z : wt (0 : C).val = 0 := by simp [wt]
  have o : wt a.val = 32 := wt_ones
  change S.card = _
  split
  · rename_i he
    rcases he with rfl|rfl
    · apply card_eq_one.mpr
      refine ⟨0,?_⟩
      ext x
      rw [mem_singleton]
      constructor
      · intro hx
        rcases two x hx with h0|rfl
        · exact h0
        · have := (mem _).mp hx
          omega
      · rintro rfl
        exact (mem _).mpr z
    · apply card_eq_one.mpr
      refine ⟨a,?_⟩
      ext x
      rw [mem_singleton]
      constructor
      · intro hx
        rcases two x hx with rfl|ha
        · have := (mem _).mp hx
          omega
        · exact ha
      · rintro rfl
        exact (mem _).mpr o
  · rename_i he
    apply card_eq_zero.mpr
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    have e := (mem _).mp hx
    rcases two x hx with rfl|rfl <;> omega

open scoped Classical in
/-- Equal complete weight spectra can occur on opposite sides of the
extension criterion, even with the same length and dimension and with
the all-one word present. -/
theorem boundary :
    ∃ C E : Space 32, commonProfile C ∧ commonProfile E ∧
      (∀ t : ℕ, countAt C t = countAt E t) ∧
      transversals C = 160 ∧ transversals E = 272 ∧ Liftable C ∧ ¬ Liftable E := by
  have hc : commonProfile (model 4) :=
    ⟨Sample4.profile.2.1,with_one _ (model_spec 4).1 (model_spec 4).2,
      Sample4.profile.2.2⟩
  have he : commonProfile Sample5.edge :=
    ⟨Sample5.profile.2.1,Sample5.allowed,Sample5.profile.2.2⟩
  refine ⟨model 4,Sample5.edge,hc,he,?_,Sample4.answer,Sample5.answer,
    (model_spec 4).1.2.2,missing⟩
  intro t
  by_cases h : t = 12
  · rw [h,hc.2.2.1,he.2.2.1]
  by_cases k : t = 16
  · rw [k,hc.2.2.2.1,he.2.2.2.1]
  by_cases g : t = 20
  · rw [g,hc.2.2.2.2,he.2.2.2.2]
  rw [common_counts _ hc t ⟨h,k,g⟩,common_counts _ he t ⟨h,k,g⟩]

end
end LeanPool.ShortBinaryCodes.General.Hyper32
