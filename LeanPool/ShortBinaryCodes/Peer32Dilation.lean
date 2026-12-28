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

public import LeanPool.ShortBinaryCodes.Peer32Propagation

/-! Coordinate realization of all actions that preserve the parent types. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

open Relation
variable {f g : Equiv.Perm (Space 32)}

theorem commute (c : Y) : matchPerm * h 0 c = h 0 c * matchPerm := by
  have e : ∀ i : Y, ∀ x : I, get mtab (fast 0 i x) = fast 0 i (get mtab x) :=
    by decide +kernel
  apply Equiv.ext
  intro x
  simpa only [Equiv.Perm.mul_apply,forward_correct,fast_correct] using e c x

/-- Fixing the ordered edge, the five simultaneous dilations are all realized. -/
def turn (c : Y) := movement (h 0 (-c))

theorem turn_at (c : Y) : turn c D3 = D3 :=
  fixed (show Carries D3 D3 (h 0 (-c)) from h3 _ _)

theorem turn_left (c : Y) (j : X) :
    turn c (left j) = left (doublePower c * j) := by
  have t : h j 0 * h 0 (-c) = h 0 (-c) * h (doublePower c*j) 0 := by
    rw [h_mul,h_mul,mul_zero,add_zero,zero_add,zero_add,add_zero,
        ← mul_assoc,← power_add,neg_add_cancel,show doublePower 0 = 1 from rfl,one_mul]
  change acted _ _ = _
  unfold left A
  rw [← acted_mul,mul_assoc,t,← mul_assoc,commute,mul_assoc,acted_mul,
    fixed (show Carries D5 D5 (h 0 (-c)) from h5 _ _)]

theorem turn_edge (c : Y) : turn c (left 0) = left 0 := by rw [turn_left,mul_zero]

theorem root_det (u : Iso f) (v : Iso g)
    (a : f D3 = g D3) (e : f (left 0) = g (left 0)) :
    ∃ c : Y, ∀ C, basePart C → f C = g (turn c C) := by
  have q := iso_seq u (iso_inv v)
  have d : (f.trans g.symm) D3 = D3 := g.symm_apply_eq.mpr a
  have m : (f.trans g.symm) (left 0) = left 0 := g.symm_apply_eq.mpr e
  obtain ⟨b,x,_⟩ := at_edge q d m
  refine ⟨b,fun C h => ?_⟩
  have z := determined q (show Iso (turn b) from iso_move _) (d.trans (turn_at b).symm)
    (fun i => (x i).trans (turn_left b i).symm) C h
  exact g.symm_apply_eq.mp z

theorem root_part (u : Iso f) (d : basePart (f D3)) (C : Space 32) (e : basePart C) :
    basePart (f C) := by
  apply component_base.mp
  apply (component_base.mpr d).trans
  have a := component_base.mpr e
  clear e
  induction a with
  | refl => exact .refl
  | tail _ v ih => exact ih.tail ((u _ _).mp v)

theorem coordinate_action (u : Iso f) (d : Equivalent (f D3) D3) :
    ∃ p : P, ∀ C, basePart C → f C = acted C p := by
  have e := (u _ _).mp (left_edge 0)
  obtain ⟨p,a,b⟩ := shared_parent e.1 d (bridge_35 d e)
  have g : f D3 = movement p D3 := (fixed a).symm
  have k : f (left 0) = movement p (left 0) := by
    change _ = acted _ _
    rw [left_zero,← acted_mul]
    rw [left_zero] at b
    exact (fixed b).symm
  obtain ⟨c,x⟩ := root_det u (iso_move p) g k
  refine ⟨h 0 (-c) * p,fun C w => ?_⟩
  rw [acted_mul]
  exact x C w

end Squares

end
end LeanPool.ShortBinaryCodes.General.Peer32
