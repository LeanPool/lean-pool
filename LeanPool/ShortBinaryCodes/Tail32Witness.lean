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

public import LeanPool.ShortBinaryCodes.Tail32Unit

/-! The remaining discrepancy at distance eleven can only be a single
unit at an uncovered position, including when the mark is repeated. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

variable {C : Space 32} {i j : Fin 32} {z : W}

open scoped Classical in
/-- The distance inequality leaves no slack at the marked bit whenever
a word of cleared weight twenty acquires one further nonzero coordinate. -/
theorem fixed_bit (hi : j ≠ i) (hz : clear i z = unit j)
    (bound : ∀ u : C, wt (u.val + z) ≤ 21)
    (u : C) (hw : wt (clear i u.val) = 20) (hj : u.val j = 0) :
    u.val i = z i := by
  have a := bound u
  have b : wt (clear i (u.val + z)) = 21 := by
    rw [map_add,hz,wt_add_unit _ _ ((clear_other hi _).trans hj),hw]
  rw [wt_puncture i,← wt_clear,b,Pi.add_apply] at a
  apply (Class32.sumzero _ _).mp
  by_contra ne
  rw [ite_eq_right ne] at a
  omega

open scoped Classical in
theorem one_discrepancy (h : Family C) (nz : ¬ ZeroCol C) (hi : uncovered C i)
    (ji : j ≠ i) (hz : clear i z = unit j) (bound : ∀ u : C, wt (u.val + z) ≤ 21) :
    uncovered C j ∧ z = unit j := by
  let D := C.map (clear i)
  have good : Allowed D := allowed_clear C h.1 h.2.1 i hi
  have rank : Module.finrank B D = 10 := (rank_clear C h.1 i).trans h.2.1
  obtain ⟨f,ev⟩ := recover_bit C h i
  have ne : f ≠ 0 := by
    intro e
    apply nz
    refine ⟨i,fun w hw => ?_⟩
    have v := ev ⟨w,hw⟩
    rw [e] at v
    exact v.symm
  have const : ∀ x : D, wt x.val = 20 → coordinate D j x = 0 → f x = z i := by
    rintro ⟨w,⟨u,hu,rfl⟩⟩ hw hj
    change clear i u j = 0 at hj
    rw [clear_other ji] at hj
    exact (ev ⟨u,hu⟩).trans (fixed_bit ji hz bound ⟨u,hu⟩ hw hj)
  obtain ⟨eq,zero⟩ := slice_constant good rank (zero_clear C i) f (coordinate D j) ne (z i) const
  constructor
  · apply (uncovered_iff_same C h.1 h.2.1 hi j).mpr
    intro w hw
    have t := ev ⟨w,hw⟩
    rw [eq] at t
    exact (clear_other ji w).symm.trans t
  · funext k
    by_cases e : k = i
    · rw [e,zero,unit_other ji.symm]
    exact (clear_other e z).symm.trans (congrFun hz k)

open scoped Classical in
theorem discrepancy (h : Family C) (nz : ¬ ZeroCol C) (hi : uncovered C i)
    (hz : wt (clear i z) ≤ 1) (bound : ∀ u : C, wt (u.val + z) ≤ 21) :
    z = 0 ∨ ∃ j, uncovered C j ∧ z = unit j := by
  rcases small_vector _ hz with he|⟨j,he⟩
  · rcases clear_zero_cases he with t|t
    · exact .inl t
    · exact .inr ⟨i,hi,t⟩
  · have ji : j ≠ i := by
      rintro rfl
      have a := congrFun he j
      rw [clear_self,unit_self] at a
      exact zero_ne_one a
    exact .inr ⟨j,one_discrepancy h nz hi ji he bound⟩

end
end LeanPool.ShortBinaryCodes.General.Bisect32
