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

public import LeanPool.ShortBinaryCodes.Rebuild32Frame

/-! Equal minimum sets give equal codes unless their lifts are distinct
neighbours. The type of a lift does not depend on which gap is used. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
noncomputable section

open Mass32 Deep32 Peer32
variable {C E U V : Space 32} {i j : Fin 32} {p : P}

/-- The parent associated with one of the two base matrices. -/
def Side (e : Bool) := parent (Mark32.rows e)

theorem sides (x y : Bool) (a : Equivalent (Side x) (Side y)) : x = y := by
  cases x <;> cases y
  · rfl
  · exact (inequivalent a).elim
  · exact (inequivalent a.symm).elim
  · rfl

theorem lift_model (x : Idx) : lift (Mark32.rep x) 0 = Side x.1 := by
  have a := marked_over _ (base_spec x.1).1 (base_spec x.1).2 (base_zero x.1)
    (enc (sample x.2))
  exact (congrArg extension a.2.2).trans (shifted_extension _ (base_good x.1).1 _)

theorem lift_move (m : Carries C E p) (a : p j = i) :
    Carries (lift C i) (lift E j) p :=
  pull_extension_iff p (clear_mem_iff a m)

theorem lift_side (c : Family C) (a : uncovered C i) (x : Idx)
    (g : Equivalent C (Mark32.rep x)) : Equivalent (lift C i) (Side x.1) := by
  obtain ⟨q,hq,u⟩ := align ((uncovered_iff _ c.1 c.2.1 i).mp a) (model_parity x.1 x.2) g
  rw [← lift_model x]
  exact ⟨q,lift_move u hq⟩

open scoped Classical in
theorem gap_low (a : uncovered C i) (h : low C = low E) : uncovered E i := by
  intro w hw k
  have u : w ∈ low C := h.symm ▸ (show w ∈ low E from ⟨hw,k⟩)
  exact a w u.1 k

theorem closure_eq (h : low C = low E) : closure C = closure E := by
  rw [closure,closure,EvenPart,EvenPart,h]

open scoped Classical in
theorem nz_of_split (c : Family C) (e : Family E) (h : low C = low E) (n : E ≠ C) :
    ¬ ZeroCol C := by
  intro z
  have a := span_low_zero C c z
  have b : C ≤ E := by
    rw [← a,h]
    exact Submodule.span_le.mpr (fun _ hw => hw.1)
  exact n (Submodule.eq_of_le_of_finrank_eq b (c.2.1.trans e.2.1.symm)).symm

open scoped Classical in
theorem split (c : Family C) (e : Family E) (h : low C = low E) (a : uncovered C i)
    (n : E ≠ C) :
    Adj (lift C i) (lift E i) ∧ lift C i ⊓ lift E i = closure C := by
  have b := gap_low a h
  have ne : lift E i ≠ lift C i := by
    intro g
    have ge : Carries (lift C i) (lift E i) 1 := by rw [g]; exact fun _ => Iff.rfl
    have f : Carries (closure C) (closure E) 1 := by
      rw [closure_eq h]
      exact fun _ => Iff.rfl
    have l := recover c a e b ge f rfl
    exact n (Submodule.ext fun w => (l w).symm)
  have cut := closure_cut c a (nz_of_split c e h n)
  have k := intersection (opt c a) (opt e b) ne cut
    (show closure C ≤ lift E i by rw [closure_eq h]; exact closure_le e b)
  exact ⟨⟨opt c a,opt e b,ne,by rw [k]; exact cut.2.1⟩,k⟩

open scoped Classical in
theorem split_unique (c : Family C) (e : Family E) (u : Family U)
    (h : low C = low E) (k : low C = low U) (n : E ≠ C) (t : U ≠ C) : E = U := by
  obtain ⟨i,hi⟩ := c.2.2
  have g := split c e h hi n
  have r := split c u k hi t
  have cut := closure_cut c hi (nz_of_split c e h n)
  have a := second_unique (opt c hi) cut (g.2 ▸ g.1.double)
  have b : lift E i = lift U i := a.unique g r
  have cl : closure E = closure U := closure_eq (h.symm.trans k)
  have f : Carries (closure E) (closure U) 1 := by rw [cl]; exact fun _ => Iff.rfl
  have s : Carries (lift E i) (lift U i) 1 := by rw [b]; exact fun _ => Iff.rfl
  exact Submodule.ext (recover e (gap_low hi h) u (gap_low hi k) s f rfl)

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
