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

public import LeanPool.ShortBinaryCodes.Peer32Stars

/-! Pairs with only one common neighbour at a root form a circulant. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

/-- The connection set consists of the signed powers of two modulo 31. -/
def signed (d : X) := ∃ b : Y, d = doublePower b ∨ d = -doublePower b
instance signedDec (d : X) : Decidable (signed d) := by unfold signed; infer_instance

open scoped Classical in
theorem thin_left_zero (j : X) : Thin D3 (left 0) (left j) ↔ signed j := by
  have c : ∀ a : X, signed a ↔ a ≠ 0 ∧ ∀ i : X, i ≠ 0 → partner i ≠ a :=
    by decide +kernel
  rw [c]
  constructor
  · rintro ⟨e,g⟩
    refine ⟨fun k => e (congrArg left k.symm),fun i hi h => ?_⟩
    have hj : j ≠ 0 := fun k => e (congrArg left k.symm)
    have k := g _ (right_edge i) ((bridge hi hj).mpr h)
    exact hi (right_inj (k.trans right_zero.symm))
  · rintro ⟨e,g⟩
    refine ⟨fun k => e (left_inj k.symm),fun Z v w => ?_⟩
    obtain ⟨i,rfl⟩ := right_all v
    by_cases t : i = 0
    · rw [t,right_zero]
    exact (g i t ((bridge t e).mp w)).elim

open scoped Classical in
theorem thin_right_zero (i : X) : Thin (left 0) (right 0) (right i) ↔ signed i := by
  have c : ∀ a : X, signed a ↔ a ≠ 0 ∧ partner a = 0 := by decide +kernel
  rw [c]
  constructor
  · rintro ⟨e,g⟩
    refine ⟨fun k => e (congrArg right k.symm),?_⟩
    by_contra a
    have h : Across (right 0) (left (partner i)) := by rw [right_zero]; exact left_edge _
    exact a (left_inj (g _ h (build_pair i a).flip))
  · rintro ⟨e,g⟩
    refine ⟨fun k => e (right_inj k.symm),fun Z v w => ?_⟩
    rw [right_zero] at v
    obtain ⟨j,rfl⟩ := left_all v
    by_cases t : j = 0
    · rw [t]
    exact (t (((bridge e t).mp w.flip).symm.trans g)).elim

theorem thin_left (i j : X) : Thin D3 (left i) (left j) ↔ signed (j-i) := by
  have g := move_thin (iso_move (h i 0)) D3 (left 0) (left (j-i))
  change _ ↔ Thin (acted _ _) (acted _ _) (acted _ _) at g
  rw [keep_left,left_shift,left_shift,zero_add,sub_add_cancel,thin_left_zero] at g
  exact g.symm

theorem thin_right (i j : X) :
    Thin (left 0) (right i) (right j) ↔ signed (j-i) := by
  have g := move_thin (iso_move (B i)) (left 0) (right 0) (right (j-i))
  change _ ↔ Thin (acted _ _) (acted _ _) (acted _ _) at g
  rw [keep_right,right_shift,right_shift,zero_add,sub_add_cancel,thin_right_zero] at g
  exact g.symm

end Squares

end
end LeanPool.ShortBinaryCodes.General.Peer32
