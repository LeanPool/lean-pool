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

public import LeanPool.BinaryThreeWeight.PairCut
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.FinCases

/-! Exact projected cell multisets for the remaining two anchors.
The existential in the result is obtained from a one-sided check.
Surplus charts would be harmless, missing charts must fail. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
open Finset Anchor

/-- Three lists giving the encoded cells for the three projection layers. -/
abbrev Chart := List ℕ × List ℕ × List ℕ

/-- The two charts for the origin pair with second point numbered six. -/
def sixCharts : List Chart :=
  [([3,4,5,7,11,15],[1,5,8,9,10,13],[1,2,2,3,10,14]),
   ([2,4,5,6,10,14],[3,7,8,10,11,15],[4,4,5,7,8,12])]

/-- The two charts for the origin pair with second point numbered 23. -/
def longCharts : List Chart :=
  [([4,7,8,10,11,15],[2,4,5,6,8,10],[1,2,3,5,13,15]),
   ([1,2,10,13,14,15],[1,2,3,5,13,15],[2,4,5,6,8,10])]

open scoped Classical in
/-- The table counting one point at the origin and one at `(a, b)`. -/
def duo (a b : J) : Table := fun x y => (if x = 0 ∧ y = 0 then 1 else 0) +
  (if x = a ∧ y = b then 1 else 0)

/-- The multiplicity of cell `(x, y)` in the encoded list. -/
def counted (L : List ℕ) (x y : J) : ℤ := L.count (x.val+4*y.val)
/-- Check every table entry against the multiplicities in the list. -/
def sameT (T : Table) (L : List ℕ) :=
  keys.all fun x => keys.all fun y => decide (T x y = counted L x y)
/-- Check that each triple of tables is represented by a listed chart. -/
def testCharts (ts : List (Table × Table × Table)) (ls : List Chart) :=
  ts.all fun t => ls.any fun l =>
    sameT t.1 l.1 && sameT t.2.1 l.2.1 && sameT t.2.2 l.2.2

/-- Residual table triples for the origin pair with second point numbered six. -/
def sixTrials := triples (residuals 0 1 (duo 1 0)) (residuals 1 0 (duo 2 0))
    (residuals 0 0 (duo 2 1))
/-- Residual table triples for the origin pair with second point numbered 23. -/
def longTrials := triples (residuals 1 1 (duo 1 1)) (residuals 1 0 (duo 3 1))
    (residuals 1 0 (duo 3 1))

theorem six_complete : testCharts sixTrials sixCharts = true := by decide +kernel
theorem long_complete : testCharts longTrials longCharts = true := by decide +kernel

/-- The three projection-layer tables equal the cell counts of the chart. -/
def Represents (P : Prefix) (l : Chart) :=
  table 0 (P (label 0)) = counted l.1 ∧ table 1 (P (label 1)) = counted l.2.1 ∧
    table 2 (P (label 2)) = counted l.2.2

open scoped Classical in
theorem chart_correct {P : Prefix} {ts : List (Table × Table × Table)} {ls : List Chart}
    (ok : testCharts ts ls = true)
    (t : (table 0 (P (label 0)), table 1 (P (label 1)), table 2 (P (label 2))) ∈ ts) :
    ∃ l ∈ ls, Represents P l := by
  have h := List.all_eq_true.mp ok _ t
  obtain ⟨l,mem,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true_iff] at h
  have e {T : Table} {L : List ℕ} (r : sameT T L = true) : T = counted L := by
    have all : ∀ x : J, x ∈ keys := by decide
    funext x y
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp r _ (all x)) _ (all y))
  exact ⟨l,mem,e h.1.1,e h.1.2,e h.2⟩

open scoped Classical in
private theorem shape {P : Prefix} {n : Anchor.Word} (hne : n ≠ 0) (h : P 0 = {0, ptOf n})
    (i : Block) :
    table i (P 0) = duo (atBlock (left i) (ptOf n)) (atBlock (right i) (ptOf n)) := by
  have ne : (0 : Point) ≠ ptOf n := by
    intro e
    have f := value_pt n
    rw [← e] at f
    exact hne (Fin.ext f.symm)
  funext x y
  rw [table,h,sum_insert (by simpa),sum_singleton]
  simp only [duo,ite_and,show ∀ j, atBlock j 0 = 0 from fun _ => rfl]

/-- Half the sum of one and the product of the two indicated block characters. -/
def parameter (n : Anchor.Word) (i : Block) (a : J) :=
  (1 + χ a (atBlock (left i) (ptOf n)) * χ a (atBlock (right i) (ptOf n))) / 2

open scoped Classical in
private theorem signpar {P : Prefix} {n : Anchor.Word} (hne : n ≠ 0)
    (h : P 0 = {0, ptOf n}) (i : Block) (a : J) :
    param P i a = parameter n i a := by
  have ne : (0 : Point) ≠ ptOf n := by
    intro e
    have f := value_pt n
    rw [← e] at f
    exact hne (Fin.ext f.symm)
  rw [param,coeff,h,sum_insert (by simpa),sum_singleton,LinearMap.zero_apply,
    show bitSign 0 = 1 by rfl,freq,map_add,parameter,← character,← character]
  exact congrArg (fun x : ℤ => (1+x)/2) (sign_add _ _)

open scoped Classical in
theorem project_six {P : Prefix} (c : Candidate (-1) P) (h : P 0 = {0, ptOf 6}) :
    ∃ l ∈ sixCharts, Represents P l := by
  apply chart_correct six_complete
  have t := triples_mem c (.inr rfl)
  have nz : (6 : Anchor.Word) ≠ 0 := by decide
  simp only [shape nz h,signpar nz h] at t
  have spec : (parameter 6 0 1,parameter 6 0 2,parameter 6 1 1,parameter 6 1 2,
      parameter 6 2 1,parameter 6 2 2) = (0,1,1,0,0,0) := by decide +kernel
  simp only [Prod.mk.injEq] at spec
  simp only [spec.1,spec.2.1,spec.2.2.1,spec.2.2.2.1,spec.2.2.2.2.1,spec.2.2.2.2.2,
    show left 0 = 1 by rfl,show left 1 = 0 by rfl,show left 2 = 0 by rfl,
    show right 0 = 2 by rfl,show right 1 = 2 by rfl,show right 2 = 1 by rfl,
    show atBlock 0 (ptOf 6) = 2 by decide +kernel,
    show atBlock 1 (ptOf 6) = 1 by decide +kernel,
    show atBlock 2 (ptOf 6) = 0 by decide +kernel] at t
  exact t

open scoped Classical in
theorem project_long {P : Prefix} (c : Candidate (-1) P) (h : P 0 = {0, ptOf 23}) :
    ∃ l ∈ longCharts, Represents P l := by
  apply chart_correct long_complete
  have t := triples_mem c (.inr rfl)
  have nz : (23 : Anchor.Word) ≠ 0 := by decide
  simp only [shape nz h,signpar nz h] at t
  have spec : (parameter 23 0 1,parameter 23 0 2,parameter 23 1 1,parameter 23 1 2,
      parameter 23 2 1,parameter 23 2 2) = (1,1,1,0,1,0) := by decide +kernel
  simp only [Prod.mk.injEq] at spec
  simp only [spec.1,spec.2.1,spec.2.2.1,spec.2.2.2.1,spec.2.2.2.2.1,spec.2.2.2.2.2,
    show left 0 = 1 by rfl,show left 1 = 0 by rfl,show left 2 = 0 by rfl,
    show right 0 = 2 by rfl,show right 1 = 2 by rfl,show right 2 = 1 by rfl,
    show atBlock 0 (ptOf 23) = 3 by decide +kernel,
    show atBlock 1 (ptOf 23) = 1 by decide +kernel,
    show atBlock 2 (ptOf 23) = 1 by decide +kernel] at t
  exact t

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
