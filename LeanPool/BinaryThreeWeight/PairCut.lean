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

public import LeanPool.BinaryThreeWeight.GridFront
public import LeanPool.BinaryThreeWeight.PairAnchor
import all LeanPool.BinaryThreeWeight.Layers
import Mathlib.Tactic.FinCases

/-! A pure low frequency cannot have coefficient six in a singleton
layer. This cuts the entire normalized pair with difference 3. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
open Finset Anchor

/-- The low vector with value three in block zero and zeros elsewhere. -/
def pure : K := term 0 3

open scoped Classical in
private theorem plane_cap {s : ℤ} {P : Prefix} (c : Candidate s P) :
    coeff P pure (label 1) ≤ 4 := by
  obtain ⟨r,a,h⟩ := c.pass pure
  have ne : pure ≠ 0 := by
    intro e
    exact one_ne_zero (show (1:Bit) = 0 from congrFun e 0)
  rw [admissible,ite_eq_right ne] at a
  obtain ⟨v,w,m⟩ := a
  rw [← h (label 1) (.inr (.inr (.inl rfl))),m]
  let bound (t : B) : ℤ := if model (low pure + high t) = 1 then 0 else 1
  have count : ∑ t, bound t = 4 := by rw [eight]; decide +kernel
  rw [← count]
  apply sum_le_sum
  intro t _
  have k := w t
  unfold bound
  by_cases yes : model (low pure + high t) = 1
  · rw [ite_eq_left yes] at k ⊢
    simp [k]
  rw [ite_eq_right yes] at k ⊢
  rcases k with k|k <;> rw [k,bitSign] <;> split <;> decide

open scoped Classical in
/-- The character sum of the row totals at block frequency three. -/
def test3 (T : Table) : ℤ := ∑ x, rr T x * χ 3 x

open scoped Classical in
theorem test3_eq (S : Finset Point) : test3 (table 1 S) = ∑ v ∈ S, bitSign (v pure) := by
  rw [test3,row_margin]
  simp only [marginal,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  exact (character 0 3 v).symm

open scoped Classical in
/-- A table with both points at the origin. -/
def double : Table := fun x y => if x = 0 ∧ y = 0 then 2 else 0
open scoped Classical in
/-- A table with one point at each of `(0, 0)` and `(3, 0)`. -/
def side : Table := fun x y => if (x = 0 ∨ x = 3) ∧ y = 0 then 1 else 0

open scoped Classical in
/-- For each pair with mirrored column sums, test the second row character sum against four. -/
def testPair (A B : List Table) :=
  A.all fun R => B.all fun S =>
    if mirror (cc R) (cc S) then decide (4 < test3 S) else true

theorem trial3 : testPair (residuals 1 1 double) (residuals 0 0 side) = true := by
  decide +kernel

open scoped Classical in
theorem no_first_pair {P : Prefix} (c : Candidate (-1) P)
    (h0 : P 0 = {0, ptOf 3}) : False := by
  have ne : (0 : Point) ≠ ptOf 3 := by
    intro e
    have h := value_pt 3
    rw [← e] at h
    exact (by decide : (0:ℕ) ≠ 3) h
  have flat (i : Block) : table i (P 0) = if i = 0 then double else side := by
    funext x y
    rw [table,h0,sum_insert (by simpa),sum_singleton]
    revert x y i
    decide +kernel
  have par (i : Block) (a : J) (ha : a = 1 ∨ a = 2) :
      param P i a = if i = 0 then 1 else 0 := by
    rw [param,coeff,h0,sum_insert (by simpa),sum_singleton]
    rcases ha with rfl|rfl <;> revert i <;> decide +kernel
  have e := residual_mem c (.inr rfl) 0
  have f := residual_mem c (.inr rfl) 1
  rw [par 0 1 (.inl rfl),par 0 2 (.inr rfl),flat,ite_eq_left rfl,ite_eq_left rfl] at e
  rw [par 1 1 (.inl rfl),par 1 2 (.inr rfl),flat,ite_eq_right (by decide : (1:Block) ≠ 0),
    ite_eq_right (by decide : (1:Block) ≠ 0)] at f
  have same : mirror (cc (table 0 (P (label 0)))) (cc (table 1 (P (label 1)))) = true := by
    rw [col_margin,col_margin]
    exact List.all_eq_true.mpr fun x _ => decide_eq_true
      (pair_margin c 0 1 2 (by decide) (by decide) (by decide) x)
  have g := List.all_eq_true.mp (List.all_eq_true.mp trial3 _ e) _ f
  rw [ite_eq_left same] at g
  have w : 4 < test3 (table 1 (P (label 1))) := of_decide_eq_true g
  rw [test3_eq] at w
  exact (not_lt.mpr (plane_cap c)) w

open scoped Classical in
/-- The zero layer is the pair containing zero and the point numbered six or 23. -/
def CanonicalTwo (P : Prefix) :=
  P 0 = {0,ptOf 6} ∨ P 0 = {0,ptOf 23}

open scoped Classical in
theorem two_shapes {P : Prefix} (c : Candidate (-1) P)
    (mn : ∀ (g : Sym) (a : Point), a ∈ P 0 → rank P ≤ rank (g.act a P)) :
    CanonicalTwo P := by
  obtain ⟨n,h,e⟩ := four_anchors c mn
  rcases h with rfl|rfl|rfl|rfl
  · exact (no_first_pair c e).elim
  · exact .inl e
  · exact .inr e
  · exact (no_opposite c (ptOf 63) (by decide +kernel) e).elim

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
