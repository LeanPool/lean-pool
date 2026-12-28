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

public import LeanPool.ShortBinaryCodes.Tail32Slice

/-! Unit vectors, small differences, and lifting the erased bit. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Bisect32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

open scoped Classical in
/-- The binary unit vector supported at a given position. -/
def unit (i : Fin 32) : W := fun j => if j = i then 1 else 0

@[simp] theorem unit_self (i : Fin 32) : unit i i = 1 := by simp [unit]

open scoped Classical in
theorem unit_other {j i : Fin 32} (ne : j ≠ i) : unit i j = 0 := by simp [unit,ne]

theorem puncture_add_unit (w : W) (i : Fin 32) :
    puncture i (w + unit i) = puncture i w := by
  funext k
  change w _ + unit i (i.succAbove k) = w (i.succAbove k)
  rw [unit_other (Fin.succAbove_ne i k),add_zero]

theorem wt_add_unit (w : W) (i : Fin 32) (h : w i = 0) :
    wt (w + unit i) = wt w + 1 := by
  rw [wt_puncture i (w + unit i),puncture_add_unit,wt_puncture i w,Pi.add_apply,h,unit_self]
  simp [add_comm]

open scoped Classical in
theorem wt_add_unit_le (w : W) (i : Fin 32) : wt (w + unit i) ≤ wt w + 1 := by
  rw [wt_puncture i (w + unit i),puncture_add_unit,wt_puncture i w]
  split_ifs <;> omega

@[simp] theorem wt_unit (i : Fin 32) : wt (unit i) = 1 := by
  simpa [wt] using wt_add_unit 0 i rfl

open scoped Classical in
theorem small_vector (w : W) (h : wt w ≤ 1) : w = 0 ∨ ∃ j : Fin 32, w = unit j := by
  by_cases zero : w = 0
  · exact .inl zero
  have ex : ∃ j, w j ≠ 0 := by
    by_contra! hn
    exact zero (funext hn)
  obtain ⟨j,hj⟩ := ex
  refine .inr ⟨j,?_⟩
  funext k
  by_cases e : k = j
  · rw [e,unit_self]
    exact (Class32.bit _).resolve_left hj
  rw [unit_other e]
  by_contra hk
  exact e (card_le_one.mp h k (mem_filter.mpr ⟨mem_univ k,hk⟩)
    j (mem_filter.mpr ⟨mem_univ j,hj⟩))

open scoped Classical in
theorem clear_zero_cases {w : W} {i : Fin 32} (hz : clear i w = 0) :
    w = 0 ∨ w = unit i := by
  have off (j : Fin 32) (ne : j ≠ i) : w j = 0 := by
    rw [← clear_other ne w,hz]
    rfl
  rcases Class32.bit (w i) with h|h
  · left
    funext j
    by_cases ne : j = i
    · rw [ne]; exact h
    exact off j ne
  · right
    funext j
    by_cases ne : j = i
    · rw [ne,h,unit_self]
    rw [off j ne,unit_other ne]

/-- The value of the deleted bit is a functional on the cleared code, for
any choice of coordinate. The other labels have their original values. -/
theorem recover_bit (C : Space 32) (h : Family C) (i : Fin 32) :
    ∃ f : Form (C.map (clear i)), ∀ u : C,
      f ⟨_,u.val,u.property,rfl⟩ = u.val i := by
  let D := C.map (clear i)
  let a : C →ₗ[B] D := {
    toFun x := ⟨_,x.val,x.property,rfl⟩
    map_add' x y := Subtype.ext (map_add (clear i) _ _)
    map_smul' c x := Subtype.ext (map_smul (clear i) _ _) }
  have b : Function.Bijective a := by
    constructor
    · intro x y eq
      exact Subtype.ext (clear_inj C h.1 i _ x.property _ y.property
        (congrArg (fun z : D => z.val) eq))
    · intro y
      obtain ⟨x,hx,eq⟩ := y.property
      exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  let e : C ≃ₗ[B] D := LinearEquiv.ofBijective a b
  refine ⟨(coordinate C i).comp e.symm.toLinearMap,fun x => ?_⟩
  change coordinate C i (e.symm (e x)) = _
  rw [e.symm_apply_apply]
  rfl

end
end LeanPool.ShortBinaryCodes.General.Bisect32
