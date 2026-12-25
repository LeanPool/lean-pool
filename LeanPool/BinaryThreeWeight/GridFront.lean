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

public import LeanPool.BinaryThreeWeight.GridMatch
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.FinCases

/-! All three projected tables must work at once. A failed compatibility
test discards an entire zero-tag layer before filling any missing bits. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
open Finset

open scoped Classical in
/-- Subtract `A` from each enumerated table that dominates it entry by entry. -/
def residuals (p q : ℤ) (A : Table) :=
  (tables p q).filterMap fun M =>
    if keys.all (fun i => keys.all fun j => decide (A i j ≤ M i j)) then some (M-A) else none

open scoped Classical in
theorem residual_mem {s : ℤ} {P : Prefix} (c : Candidate s P)
    (hs : s = 1 ∨ s = -1) (i : Block) :
    table i (P (label i)) ∈ residuals (param P i 1) (param P i 2) (table i (P 0)) := by
  apply List.mem_filterMap.mpr
  refine ⟨_,(mixed c hs i).mem,?_⟩
  have ok : (keys.all fun x => keys.all fun y =>
      decide (table i (P 0) x y ≤ joint P i x y)) = true := by
    refine List.all_eq_true.mpr fun x _ => List.all_eq_true.mpr fun y _ => decide_eq_true ?_
    rw [joint,Pi.add_apply]
    apply le_add_of_nonneg_right
    have k := cell_count (P (label i)) i (x,y)
    dsimp only at k
    omega
  rw [ite_eq_left ok,joint,add_sub_cancel_left]

/-- Test whether one margin is the reverse of the other. -/
def mirror (a b : Margin) : Bool := keys.all fun x => decide (a x = b (flip x))

open scoped Classical in
/-- Triples of tables whose margins match in reverse order on each shared block. -/
def triples (A B C : List Table) :=
  A.flatMap fun U => B.flatMap fun V =>
    if mirror (cc U) (cc V) then
      C.filterMap fun W =>
        if mirror (rr U) (cc W) && mirror (rr V) (rr W) then some (U,V,W) else none
    else []

open scoped Classical in
theorem triples_mem {s : ℤ} {P : Prefix} (c : Candidate s P)
    (hs : s = 1 ∨ s = -1) :
    (table 0 (P (label 0)), table 1 (P (label 1)), table 2 (P (label 2))) ∈
      triples (residuals (param P 0 1) (param P 0 2) (table 0 (P 0)))
        (residuals (param P 1 1) (param P 1 2) (table 1 (P 0)))
        (residuals (param P 2 1) (param P 2 2) (table 2 (P 0))) := by
  refine List.mem_flatMap.mpr ⟨_,residual_mem c hs 0,List.mem_flatMap.mpr
    ⟨_,residual_mem c hs 1,?_⟩⟩
  have h (i j k : Block) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      mirror (marginal k (P (label i))) (marginal k (P (label j))) = true := by
    exact List.all_eq_true.mpr (fun x _ => decide_eq_true (pair_margin c i j k ij ik jk x))
  rw [col_margin,col_margin,show right 0 = 2 by rfl,show right 1 = 2 by rfl,
      ite_eq_left (h 0 1 2 (by decide) (by decide) (by decide))]
  refine List.mem_filterMap.mpr ⟨_,residual_mem c hs 2,?_⟩
  rw [row_margin,col_margin,row_margin,row_margin,show left 0 = 1 by rfl,
      show right 2 = 1 by rfl,show left 1 = 0 by rfl,show left 2 = 0 by rfl]
  rw [ite_eq_left (Bool.and_eq_true_iff.mpr
    ⟨h 0 2 1 (by decide) (by decide) (by decide),
     h 1 2 0 (by decide) (by decide) (by decide)⟩)]

open scoped Classical in
/-- The table with one unit at each of the two opposite diagonal corners. -/
def ends : Table := fun x y => (if x = 0 ∧ y = 0 then 1 else 0) +
    (if x = 3 ∧ y = 3 then 1 else 0)

theorem end_trial :
    (triples (residuals 1 1 ends) (residuals 1 1 ends) (residuals 1 1 ends)).isEmpty = true := by
  decide +kernel

open scoped Classical in
/-- An actual subcase of the two-point branch. -/
theorem no_opposite {P : Prefix} (c : Candidate (-1) P)
    (v : Point) (hv : ∀ i, atBlock i v = 3) (h0 : P 0 = {0, v}) : False := by
  have ne : (0 : Point) ≠ v := by
    intro e
    have h := hv 0
    rw [← e] at h
    exact (by decide : (0:J) ≠ 3) h
  have flat (i : Block) : table i (P 0) = ends := by
    funext x y
    rw [table,h0,sum_insert (by simpa),sum_singleton,hv,hv]
    change (if x = 0 then if y = 0 then (1:ℤ) else 0 else 0) +
      (if x = 3 then if y = 3 then (1:ℤ) else 0 else 0) = _
    simp [ends,ite_and]
  have par (i : Block) (a : J) (ha : a = 1 ∨ a = 2) : param P i a = 1 := by
    rw [param,coeff,h0,sum_insert (by simpa),sum_singleton,freq,map_add,bitSign]
    have h : bitSign (v (term (left i) a) + v (term (right i) a)) =
        χ a 3 * χ a 3 := by
      rw [show bitSign (v (term (left i) a) + v (term (right i) a)) =
        bitSign (v (term (left i) a)) * bitSign (v (term (right i) a)) from sign_add _ _,
        character,character,hv,hv]
    rw [map_add,h]
    rcases ha with rfl|rfl <;> rfl
  have e := triples_mem c (.inr rfl)
  simp only [flat,fun i => par i 1 (.inl rfl),fun i => par i 2 (.inr rfl)] at e
  rw [List.isEmpty_iff.mp end_trial] at e
  exact List.not_mem_nil e

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
