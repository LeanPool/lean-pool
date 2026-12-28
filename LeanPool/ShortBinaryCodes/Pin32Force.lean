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

public import LeanPool.ShortBinaryCodes.Pin32Align
public import LeanPool.ShortBinaryCodes.Force31

/-! The distance theorem of length 31 forces the marked column to be parity.
Only repeated copies of that column can supply another uncovered position. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pin32
open Finset Sharp32
noncomputable section

open scoped Classical in
theorem allowed_clear (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) (i : Fin 32) (h : uncovered C i) :
    Allowed (C.map (clear i)) := by
  obtain ⟨a,k⟩ := (deletion_iff C hd hk i).mp h
  have spec := Base31.forced _ a k
  intro y hy
  obtain ⟨w,hw,eq⟩ := y.property
  have ne : w ≠ 0 := by
    intro e
    rw [e,map_zero] at eq
    exact hy (Subtype.ext eq.symm)
  let x : C.map (puncture i) := ⟨_,w,hw,rfl⟩
  have ax : x ≠ 0 := fun e =>
    puncture_ne C hd i hw ne (congrArg (fun z : C.map (puncture i) => z.val) e)
  rw [← eq,wt_clear]
  exact spec x ax

open scoped Classical in
theorem parity_of_allowed {D : Space 32} (h : Allowed D) :
    ∀ w ∈ D, wt w % 2 = 0 := by
  intro w hw
  by_cases e : w = 0
  · simp [e,wt]
  have a : wt w = 12 ∨ wt w = 16 ∨ wt w = 20 :=
    h ⟨w,hw⟩ (fun he => e (congrArg (fun a : D => a.val) he))
  omega

theorem uncovered_of_parity {C : Space 32} {i : Fin 32} (h : parityAt C i) :
    uncovered C i := by
  intro w hw e
  exact (h w hw).mpr (by rw [e])

open scoped Classical in
theorem uncovered_iff (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) (i : Fin 32) :
    uncovered C i ↔ parityAt C i := by
  refine ⟨?_,uncovered_of_parity⟩
  intro h w hw
  have even := parity_of_allowed (allowed_clear C hd hk i h) (clear i w) ⟨w,hw,rfl⟩
  rw [wt_clear] at even
  have a := wt_puncture i w
  by_cases e : w i = 0
  · rw [ite_eq_left e] at a
    exact iff_of_true e (by omega)
  · rw [ite_eq_right e] at a
    exact iff_of_false e (by omega)

open scoped Classical in
theorem uncovered_iff_same (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) {i : Fin 32} (hi : uncovered C i)
    (j : Fin 32) : uncovered C j ↔ ∀ w ∈ C, w j = w i := by
  constructor
  · exact fun hj => same_column ((uncovered_iff C hd hk j).mp hj)
      ((uncovered_iff C hd hk i).mp hi)
  · intro h w hw e
    exact (h w hw).trans (hi w hw e)

theorem zero_clear (C : Space 32) (i : Fin 32) :
    ∀ x : C.map (clear i), x.val i = 0 := by
  intro x
  obtain ⟨w,_,eq⟩ := x.property
  rw [← eq,clear_self]

open scoped Classical in
theorem zero_unique (D : Space 32) (hw : Allowed D) (hk : Module.finrank (ZMod 2) D = 10)
    {i j : Fin 32} (hi : ∀ x : D, x.val i = 0) (hj : ∀ x : D, x.val j = 0) :
    i = j := by
  let : Fintype D := Fintype.ofFinite D
  have le := zeros_le_one D hw hk
  unfold zeros at le
  exact card_le_one.mp le i (mem_filter.mpr ⟨mem_univ i,hi⟩) j
    (mem_filter.mpr ⟨mem_univ j,hj⟩)

open scoped Classical in
theorem nonzero_off (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) {i : Fin 32} (hi : uncovered C i)
    {j : Fin 32} (hj : j ≠ i) : ∃ x : C, x.val j ≠ 0 := by
  by_contra! z
  apply hj
  refine zero_unique _ (allowed_clear C hd hk i hi) ((rank_clear C hd i).trans hk)
    ?_ (zero_clear C i)
  intro x
  obtain ⟨w,hw,eq⟩ := x.property
  rw [← eq,clear_other hj]
  exact z ⟨w,hw⟩

open scoped Classical in
/-- Apart from the marked coordinate, distinct labels give distinct functionals. -/
theorem distinct_off (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) {i : Fin 32} (hi : uncovered C i)
    {a b : Fin 32} (ha : a ≠ i) (hb : b ≠ i)
    (eq : ∀ w ∈ C, w a = w b) : a = b := by
  let D := C.map (clear i)
  have sep : PairSumsDistinct D :=
    (length32_pair_criterion D (allowed_clear C hd hk i hi)).mp ((rank_clear C hd i).trans hk)
  have e (x : D) : x.val a = x.val b := by
    obtain ⟨w,hw,h⟩ := x.property
    rw [← h,clear_other ha,clear_other hb,eq w hw]
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with k|k
  · exact (sep a i b i h k (fun x => by rw [e x])).1
  · exact (ha (sep a i i b h k (fun x => by rw [e x,add_comm])).1).elim
  · exact (hb (sep i a b i h k (fun x => by rw [e x,add_comm])).1.symm).elim
  · exact (sep i a i b h k (fun x => by rw [e x])).2

open scoped Classical in
theorem uncovered_at_most_two (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) :
    (univ.filter (uncovered C)).card ≤ 2 := by
  let s := univ.filter (uncovered C)
  change s.card ≤ 2
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    have h := (mem_filter.mp hi).2
    by_cases ex : ∃ j ∈ s, j ≠ i
    · obtain ⟨j,hj,ne⟩ := ex
      have sub : s ⊆ {i,j} := by
        intro t ht
        by_cases e : t = i
        · simp [e]
        have a := (uncovered_iff_same C hd hk h t).mp (mem_filter.mp ht).2
        have b := (uncovered_iff_same C hd hk h j).mp (mem_filter.mp hj).2
        have eq := distinct_off C hd hk h e ne (fun w hw => (a w hw).trans (b w hw).symm)
        simp [eq]
      exact (card_le_card sub).trans card_le_two
    · have sub : s ⊆ {i} := by
        intro t ht
        exact mem_singleton.mpr (Classical.byContradiction fun n => ex ⟨t,ht,n⟩)
      exact (card_le_card sub).trans (by simp)
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
    decide

end
end LeanPool.ShortBinaryCodes.General.Pin32
