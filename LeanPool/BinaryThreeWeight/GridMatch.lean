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

public import LeanPool.BinaryThreeWeight.GridPrune
import all LeanPool.BinaryThreeWeight.Layers
import Mathlib.Tactic.FinCases

/-! Two neighbouring residual tables must agree after complementing
both bits of their shared block. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
open Finset

/-- The number of points taking the value `x` in block `k`. -/
def marginal (k : Block) (S : Finset Point) (x : J) : ℤ :=
  ∑ v ∈ S, if atBlock k v = x then 1 else 0

/-- The complement of the two bits of a grid index. -/
def flip (x : J) : J := ⟨3 - x.val,by omega⟩

private theorem sym_char : ∀ a x : J, χ a x * χ a 3 = χ a (flip x) := by
  decide +kernel

theorem fourier_marginal (k : Block) (P : Prefix) (b : Tag) (x : J) :
    ∑ a, coeff P (term k a) b * χ a x = 4 * marginal k (P b) x := by
  have orth : ∀ y x : J, (∑ a, χ a y * χ a x) = 4 * (if y = x then 1 else 0) := by
    decide +kernel
  simp only [coeff,marginal,sum_mul,character,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => orth _ _

private theorem lab (i : Block) : small (label i) := by
  fin_cases i
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

private theorem nonzero (k : Block) (a : J) (ha : a ≠ 0) : term k a ≠ 0 := by
  have ne : term k a (aIdx k) ≠ 0 ∨ term k a (bIdx k) ≠ 0 := by
    revert k a
    decide +kernel
  intro h
  rw [h] at ne
  exact ne.elim (· rfl) (· rfl)

private theorem paired (i j k : Block) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : J) (ha : a ≠ 0) (t : B)
    (neg : model (low (term k a) + high t) ≠ 1) :
    bitSign (label i t) = bitSign (label j t) * χ a 3 := by
  obtain ⟨u,rfl⟩ := octet.surjective t
  revert i j k a u
  decide +kernel

theorem pair_frequency {s : ℤ} {P : Prefix} (c : Candidate s P)
    (i j k : Block) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : J) :
    coeff P (term k a) (label i) = coeff P (term k a) (label j) * χ a 3 := by
  by_cases ha : a = 0
  · subst a
    have zero : term k 0 = 0 := by
      unfold term
      simp [show xBit 0 = 0 by rfl,show yBit 0 = 0 by rfl]
    have spec (r : Block) : size s (label r) = 5 - s := by
      fin_cases r
      · change 6 - (-1) - 1 - 1 + s * (-1) = _
        omega
      · change 6 - 1 - (-1) - 1 + s * (-1) = _
        omega
      · change 6 - 1 - 1 - (-1) + s * (-1) = _
        omega
    simp only [zero,coeff,map_zero,show bitSign 0 = 1 by rfl,show χ 0 3 = 1 by rfl,
      sum_const,nsmul_eq_mul,mul_one,c.number _ (lab i),c.number _ (lab j),spec]
  obtain ⟨r,ok,e⟩ := c.pass (term k a)
  rw [admissible,ite_eq_right (nonzero k a ha)] at ok
  obtain ⟨f,w,m⟩ := ok
  rw [← e _ (lab i),← e _ (lab j),m,m,sum_mul]
  apply sum_congr rfl
  intro t _
  by_cases h : model (low (term k a) + high t) = 1
  · have ht := w t
    rw [ite_eq_left h] at ht
    simp [ht]
  rw [paired i j k hij hik hjk a ha t h,mul_assoc]

theorem pair_margin {s : ℤ} {P : Prefix} (c : Candidate s P)
    (i j k : Block) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : J) :
    marginal k (P (label i)) x = marginal k (P (label j)) (flip x) := by
  have h := fourier_marginal k P (label i) x
  have e (a : J) : χ a 3 * χ a x = χ a (flip x) := (mul_comm _ _).trans (sym_char a x)
  simp_rw [pair_frequency c i j k hij hik hjk,mul_assoc,e] at h
  rw [fourier_marginal] at h
  omega

theorem row_margin (S : Finset Point) (i : Block) :
    rr (table i S) = marginal (left i) S := by
  funext x
  unfold rr table marginal
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h : x = atBlock (left i) v
  · simp [h]
  simp [h,Ne.symm h]

theorem col_margin (S : Finset Point) (i : Block) :
    cc (table i S) = marginal (right i) S := by
  funext x
  unfold cc table marginal
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp [eq_comm]

/-- Row sums for the left block and column sums otherwise. -/
def edge (i k : Block) (D : Table) : Margin := if k = left i then rr D else cc D

theorem edge_table (S : Finset Point) (i k : Block) (h : i ≠ k) :
    edge i k (table i S) = marginal k S := by
  rw [edge,row_margin,col_margin]
  split
  · rename_i eq
    rw [eq]
  rename_i ne
  have e : right i = k := by revert i k; decide
  rw [e]

theorem match_tables {s : ℤ} {P : Prefix} (c : Candidate s P)
    (i j k : Block) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : J) :
    edge i k (joint P i - table i (P 0)) x =
      edge j k (joint P j - table j (P 0)) (flip x) := by
  rw [joint,joint,add_sub_cancel_left,add_sub_cancel_left,edge_table _ _ _ hik,
    edge_table _ _ _ hjk]
  exact pair_margin c i j k hij hik hjk x

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
