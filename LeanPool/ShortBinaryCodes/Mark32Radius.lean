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

public import LeanPool.ShortBinaryCodes.Mark32Incident
public import LeanPool.ShortBinaryCodes.Deep32Base

/-! The all-one vector is always a deep hole of the uncovered family. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

open Deep32 Mass32

open scoped Classical in
theorem inventory (C : Space 32) (h : Family C) :
    (ZeroCol C ∧ Counts C 310 0 527 0 186 0) ∨
    (Repeated C ∧ Counts C 190 120 255 272 66 120) ∨
    (Projective C ∧ Triple C ∧ Counts C 158 152 255 272 98 88) ∨
    (Projective C ∧ ¬Triple C ∧ Counts C 150 160 271 256 90 96) := by
  obtain ⟨j,g⟩ := covers C h
  have t := (transfer g j.2).mpr (model_table j.1 j.2)
  obtain ⟨z,r,p⟩ := kind j C g
  have k : Triple C ↔ paired j.2 = true ∧ j.2 ≠ 3 :=
    (show Triple C ↔ Triple (Mark32.rep j) from
      ⟨triple_pull g.symm,triple_pull g⟩).trans (incident _ _)
  unfold Table at t
  split at t
  · exact Or.inl ⟨z.mpr (by assumption),t⟩
  right
  split at t
  · exact Or.inl ⟨r.mpr (by assumption),t⟩
  right
  have a := p.mpr ⟨by assumption,by assumption⟩
  split at t
  · exact Or.inl ⟨a,k.mpr ⟨by assumption,by assumption⟩,t⟩
  · exact Or.inr ⟨a,fun h' => (by assumption : ¬paired j.2 = true) (k.mp h').1,t⟩

open scoped Classical in
theorem has_weight {C : Space 32} {n : ℕ} (h : 0 < countAt C n) :
    ∃ x : C, wt x.val = n := by
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨x,hx⟩ := Finset.card_pos.mp h
  exact ⟨x,(Finset.mem_filter.mp hx).2⟩

open scoped Classical in
theorem family_max (C : Space 32) (h : Family C) :
    (ZeroCol C ∧ Allowed C ∧ 0 < countAt C 20) ∨ (¬ZeroCol C ∧ 0 < countAt C 21) := by
  obtain ⟨j,g⟩ := covers C h
  have t := (transfer g j.2).mpr (model_table j.1 j.2)
  have z := (kind j C g).1
  unfold Table Counts at t
  split at t
  · rename_i e
    left
    refine ⟨z.mpr e,g.symm.allowed ?_,by omega⟩
    rw [Mark32.rep,e,model_zero]
    exact (base_spec _).1
  · right
    exact ⟨fun h' => (by assumption : j.2 ≠ 0) (z.mp h'),by split_ifs at t <;> omega⟩

open scoped Classical in
theorem radius (C : Space 32) (h : Family C) :
    (∀ y, distance C y ≤ distance C ones) ∧
    distance C ones = if ZeroCol C then 12 else 11 := by
  have avoid : ones ∉ C := by
    intro he
    have z := all_weights C h ones he
    rw [wt_ones] at z
    omega
  have low : 11 ≤ distance C ones := by
    apply (dist_ge _ _ _).mpr
    intro x
    have z := all_weights C h x.val x.property
    have t := wt_flip x.val
    omega
  rcases family_max C h with ⟨hz,ha,t⟩|⟨hz,t⟩
  · rw [ite_eq_left hz]
    have bound (y : W) : distance C y ≤ 12 := by
      by_cases hy : 12 ≤ distance C y
      · have m := ((flip_end C ha h.2.1 y).mp hy)
        obtain ⟨x,hx⟩ := has_weight t
        have q := distance_le C y ⟨_,C.add_mem x.property m⟩
        change distance C y ≤ wt (x.val + (y + ones) + y) at q
        rw [add_comm y ones,add_assoc x.val,add_assoc ones,Class32.cancelFun,add_zero] at q
        have f := wt_flip x.val
        omega
      · omega
    have b := (flip_end C ha h.2.1 ones).mpr (by rw [Class32.cancelFun]; exact C.zero_mem)
    exact ⟨fun y => (bound y).trans b,le_antisymm (bound _) b⟩
  · rw [ite_eq_right hz]
    obtain ⟨x,hx⟩ := has_weight t
    have out : ¬Allowed C := by
      intro ha
      have ne : x ≠ 0 := by rintro rfl; simp [wt] at hx
      have a := ha x ne
      omega
    have bound (y : W) : distance C y ≤ 11 := by
      by_contra! hy
      exact out (((far_iff_flip C h.1 h.2.1 avoid y).mp hy).1)
    exact ⟨fun y => (bound y).trans low,le_antisymm (bound _) low⟩

end
end LeanPool.ShortBinaryCodes.General.Bisect32
