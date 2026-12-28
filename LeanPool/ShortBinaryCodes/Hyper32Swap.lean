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

public import LeanPool.ShortBinaryCodes.Hyper32Base

/-! A repeated pair gives a second parent by a transposition. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32

/-- Transposition of the first two labelled coordinates. -/
def pairSwap : P := Equiv.swap (0 : Fin 32) 1

open scoped Classical in
theorem fixes_pair (w : W) (h : w 0 = w 1) : pull pairSwap w = w := by
  funext i
  change w (Equiv.swap (0 : Fin 32) 1 i) = w i
  by_cases a : i = 0
  · subst i; rw [Equiv.swap_apply_left,h]
  by_cases b : i = 1
  · subst i; rw [Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne a b]

open scoped Classical in
theorem pair_carries (C : Space 32) (h : ∀ w ∈ C, w 0 = w 1) :
    Carries C C pairSwap := by
  have perm (w : W) (hw : w ∈ C) : pull pairSwap w = w := fixes_pair w (h w hw)
  intro w
  change w ∈ C ↔ pull pairSwap w ∈ C
  constructor
  · intro hw; rwa [perm w hw]
  · intro hw
    have e : pull pairSwap (pull pairSwap w) = w := by
      funext i
      change w (pairSwap (pairSwap i)) = w i
      simp [pairSwap]
    exact e ▸ (show pull pairSwap (pull pairSwap w) ∈ C by rw [perm _ hw]; exact hw)

open scoped Classical in
theorem pair_rows (r : Rows)
    (h : ∀ i, row (axis r together 0) 0 i 0 = row (axis r together 0) 0 i 1) :
    Carries (cut r together 0) (cut r together 0) pairSwap := by
  apply pair_carries
  intro w hw
  change w ∈ Submodule.span B (Set.range (row (axis r together 0) 0)) at hw
  induction hw using Submodule.span_induction with
  | mem _ e => obtain ⟨i,rfl⟩ := e; exact h i
  | zero => rfl
  | add a b _ _ ha hb => simp only [Pi.add_apply,ha,hb]
  | smul a x _ hx => simp only [Pi.smul_apply,hx]

open scoped Classical in
private theorem two (w : W) (h : w 0 ≠ w 1) : wt (w + pull pairSwap w) = 2 := by
  have e : (univ.filter fun i => (w + pull pairSwap w) i ≠ 0) = {0,1} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,Pi.add_apply,mem_insert,mem_singleton]
    change w i + w (pairSwap i) ≠ 0 ↔ i = 0 ∨ i = 1
    have bit : ∀ x y : B, x + y ≠ 0 ↔ x ≠ y := by decide
    by_cases a : i = 0
    · subst i; simp [pairSwap,bit,h]
    by_cases b : i = 1
    · subst i; simp [pairSwap,bit,Ne.symm h]
    · rw [pairSwap,Equiv.swap_apply_of_ne_of_ne a b,bit]; simp [a,b]
  rw [wt,e]
  decide

open scoped Classical in
theorem pair_bad (r : Rows) (hr : Good r)
    (h : ∀ i, row (axis r together 0) 0 i 0 = row (axis r together 0) 0 i 1)
    (ne : r 1 0 ≠ r 1 1) :
    ∃ p : P, Carries (cut r together 0) (cut r together 0) p ∧
      ¬ Carries (parent r) (parent r) p := by
  refine ⟨pairSwap,pair_rows r h,?_⟩
  intro hp
  let w := r 1
  have hw : w ∈ parent r := parent_mem r 1
  have h' : pull pairSwap w ∈ parent r := (hp w).mp hw
  have positive : w + pull pairSwap w ≠ 0 := by
    intro e
    have := two w ne
    rw [e] at this
    simp [wt] at this
  have ha := extended_far _ hr.2.1 ⟨_,(parent r).add_mem hw h'⟩
    (fun p => positive (congrArg (fun x : parent r => x.val) p))
  change 12 ≤ wt (w + pull pairSwap w) at ha
  rw [two w ne] at ha
  omega

end
end LeanPool.ShortBinaryCodes.General.Hyper32
