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

public import LeanPool.BinaryThreeWeight.GridLink
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Enumerate margins in residue classes. Four by four tables in this module
are indexed by row first, as in GridLink. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
open Finset

/-- Four integer totals along one edge of a table. -/
abbrev Margin := J → ℤ
/-- Row sums of the table. -/
def rr (M : Table) : Margin := fun i => ∑ j, M i j
/-- Column sums of the table. -/
def cc (M : Table) : Margin := fun j => ∑ i, M i j
/-- Twice the weighted sum of the two bit indicators at `i`. -/
def bump (p q : ℤ) (i : J) := 2*p*hitBit 1 i + 2*q*hitBit 2 i
/-- Numerator of a table entry reconstructed from its margins and mixed coefficients. -/
def num (p q : ℤ) (R C : Margin) (i j : J) :=
  R i + C j - 2 + p * χ 1 i * χ 1 j + q * χ 2 i * χ 2 j

variable {M : Table} {p q : ℤ}

private theorem bitSum (a : J) (ha : a = 1 ∨ a = 2) : (∑ i, hitBit a i) = 2 := by
  rcases ha with rfl|rfl <;> decide +kernel

theorem Mixed.row (h : Mixed M p q) (i : J) :
    rr M i = 4*M i 0 + rr M 0 - 4*M 0 0 + bump p q i := by
  have e := sum_congr (s₁ := univ) rfl (fun j _ => h.rule i j)
  simp only [sum_add_distrib,sum_sub_distrib, ← mul_sum, bitSum 1 (.inl rfl),
    bitSum 2 (.inr rfl),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  unfold rr bump
  push_cast at e
  linarith

theorem Mixed.col (h : Mixed M p q) (j : J) :
    cc M j = 4*M 0 j + cc M 0 - 4*M 0 0 + bump p q j := by
  have e := sum_congr (s₁ := univ) rfl (fun i _ => h.rule i j)
  simp only [sum_add_distrib,sum_sub_distrib, ← sum_mul, ← mul_sum, bitSum 1 (.inl rfl),
    bitSum 2 (.inr rfl),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  unfold cc bump
  push_cast at e
  linarith

theorem Mixed.origin (h : Mixed M p q) :
    4*M 0 0 = rr M 0 + cc M 0 - 2 + p + q := by
  have e : ∑ i, rr M i = 8 := h.total
  rw [sum_congr (s₁ := univ) rfl (fun i _ => h.row i)] at e
  simp only [bump,sum_add_distrib,sum_sub_distrib, ← mul_sum, bitSum 1 (.inl rfl),
    bitSum 2 (.inr rfl),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  push_cast at e
  unfold cc
  linarith

theorem Mixed.entry (h : Mixed M p q) (i j : J) :
    4 * M i j = num p q (rr M) (cc M) i j := by
  have e : ∀ a x, χ a x = 1 - 2 * hitBit a x := by decide +kernel
  unfold num
  rw [h.row,h.col,h.rule i j]
  simp only [e,bump]
  linarith [h.origin]

/-- The three smallest nonnegative integers congruent to `z` modulo four. -/
def opts (z : ℤ) : List ℤ := let a := z%4; [a,a+4,a+8]

/-- A margin with the specified first three entries and total eight. -/
def margin (a b c : ℤ) : Margin := ![a,b,c,8-a-b-c]

/-- Possible margins with initial residue `u` and the two prescribed residue shifts. -/
def margins (p q u : ℤ) : List Margin :=
  (opts u).flatMap fun a => (opts (u+2*p)).flatMap fun b =>
    (opts (u+2*q)).flatMap fun c => if a+b+c ≤ 8 then [margin a b c] else []

private theorem inOpts (x u : ℤ) (nn : 0 ≤ x) (le : x ≤ 8)
    (eq : x % 4 = u % 4) : x ∈ opts u := by
  simp only [opts,List.mem_cons,List.not_mem_nil]
  omega

theorem inMargins (p q u : ℤ) (R : Margin) (nn : ∀ i, 0 ≤ R i)
    (tot : ∑ i, R i = 8) (res : ∀ i, R i % 4 = (u + bump p q i) % 4) :
    R ∈ margins p q u := by
  have a := nn 0
  have b := nn 1
  have c := nn 2
  have d := nn 3
  have t : R 0 + (R 1 + (R 2 + R 3)) = 8 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero] at tot
    exact tot
  have z := res 0
  have o := res 1
  have w := res 2
  have ez : bump p q 0 = 0 := by
    change 2*p*0+2*q*0 = 0
    ring
  have eo : bump p q 1 = 2*p := by
    change 2*p*1+2*q*0 = _
    ring
  have ew : bump p q 2 = 2*q := by
    change 2*p*0+2*q*1 = _
    ring
  rw [ez,add_zero] at z
  rw [eo] at o
  rw [ew] at w
  refine List.mem_flatMap.mpr ⟨R 0,inOpts _ _ a (by omega) z,List.mem_flatMap.mpr
    ⟨R 1,inOpts _ _ b (by omega) o,List.mem_flatMap.mpr ⟨R 2,inOpts _ _ c (by omega) w,?_⟩⟩⟩
  rw [ite_eq_left (by omega),List.mem_singleton]
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change R 3 = 8 - R 0 - R 1 - R 2
    omega

/-- All four grid indices in increasing order. -/
def keys : List J := [0,1,2,3]
/-- The table obtained by dividing each reconstructed numerator by four. -/
def buildTable (p q : ℤ) (R C : Margin) : Table := fun i j => num p q R C i j / 4
/-- Check that all reconstructed numerators are nonnegative. -/
def ok (p q : ℤ) (R C : Margin) : Bool :=
  keys.all fun i => keys.all fun j => decide (0 ≤ num p q R C i j)
/-- Tables built from compatible margins for the parameters `p` and `q`. -/
def tables (p q : ℤ) : List Table :=
  [0,1,2,3].flatMap fun u =>
    (margins p q u).flatMap fun R =>
      (margins p q (2-p-q-u)).flatMap fun C =>
        if ok p q R C then [buildTable p q R C] else []

theorem Mixed.mem (h : Mixed M p q) : M ∈ tables p q := by
  let u := rr M 0 % 4
  have hu : u ∈ ([0,1,2,3] : List ℤ) := by
    simp only [List.mem_cons,List.not_mem_nil]
    unfold u
    omega
  have hr : rr M ∈ margins p q u := by
    apply inMargins _ _ _ (rr M) (fun _ => sum_nonneg (fun _ _ => h.nn _ _)) h.total
    intro i
    have := h.row i
    unfold u
    omega
  have hc : cc M ∈ margins p q (2-p-q-u) := by
    apply inMargins _ _ _ (cc M) (fun _ => sum_nonneg (fun _ _ => h.nn _ _))
    · unfold cc
      rw [sum_comm]
      exact h.total
    intro i
    have := h.col i
    have := h.origin
    unfold u
    omega
  have pass : ok p q (rr M) (cc M) = true := by
    unfold ok
    simp only [List.all_eq_true,decide_eq_true_eq]
    intro i _ j _
    rw [← h.entry]
    exact mul_nonneg (by decide) (h.nn i j)
  refine List.mem_flatMap.mpr ⟨u,hu,List.mem_flatMap.mpr ⟨_,hr,List.mem_flatMap.mpr ⟨_,hc,?_⟩⟩⟩
  rw [ite_eq_left pass,List.mem_singleton]
  funext i j
  rw [buildTable,← h.entry]
  omega

/-- The five integers from negative two through two. -/
def signed : List ℤ := [-2,-1,0,1,2]
/-- All tables generated with `|p| + |q| ≤ 2`. -/
def atlas := signed.flatMap fun p => signed.flatMap fun q =>
  if |p| + |q| ≤ 2 then tables p q else []

theorem inAtlas {s : ℤ} {P : Prefix} (c : Candidate s P) (hs : s = 1 ∨ s = -1) (i : Block) :
    joint P i ∈ atlas := by
  have h := mixed c hs i
  have f := h.bound
  have d (x : ℤ) (hx : |x| ≤ 2) : x ∈ signed := by
    simp only [signed,List.mem_cons,List.not_mem_nil]
    rw [abs_eq_max_neg] at hx
    omega
  refine List.mem_flatMap.mpr ⟨_,d (param P i 1) (by linarith [abs_nonneg (param P i 2)]),
    List.mem_flatMap.mpr ⟨_,d (param P i 2) (by linarith [abs_nonneg (param P i 1)]),?_⟩⟩
  rw [ite_eq_left f]
  exact h.mem

theorem atlas_length : atlas.length = 136 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
