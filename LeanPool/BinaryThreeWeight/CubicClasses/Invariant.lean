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

public import LeanPool.BinaryThreeWeight.CubicClasses.WalshProof
import Mathlib.Tactic.Ring

/-! The number of Walsh coefficients of magnitude eight is affine invariant. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Twist Bias Finset

/-- Recover the vector of a linear functional from the coordinate vectors. -/
def dualVector (l : Frequency) : V := fun j => l (Pi.single j 1)

open scoped Classical in
theorem dual_right (l : Frequency) : chr (dualVector l)=l := by
  apply LinearMap.ext
  intro x
  have decomp : ∑ i : Fin 9, x i • (Pi.single i 1 : V)=x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change (∑ i : Fin 9, dualVector l i * x i)=l x
  conv => rhs; rw [← decomp]
  rw [map_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem dual_left (x : V) : dualVector (chr x)=x := by
  funext j
  simp [dualVector,chr,Pi.single_apply]

open scoped Classical in
/-- The coordinate identification of the vector space with its dual. -/
noncomputable def dualMap : V ≃ Frequency :=
  ⟨chr,dualVector,dual_left,dual_right⟩

open scoped Classical in
/-- Number of Walsh coefficients of the sign with absolute value eight. -/
noncomputable def score (f : V → ℤ) := ∑ v, mark8 (transform f (chr v))

open scoped Classical in
/-- The count of Walsh coefficients of magnitude eight is affine invariant. -/
theorem score_eq {f g : V → ℤ} (e : Unrestricted.Change) (a : V)
    (h : ∀ x, g (e (x + a)) = f x) : score g=score f := by
  let D : Frequency ≃ Frequency := {
    toFun l := l.comp e.symm.toLinearMap
    invFun l := l.comp e.toLinearMap
    left_inv l := by ext; simp
    right_inv l := by ext; simp }
  symm
  apply Fintype.sum_equiv (dualMap.trans (D.trans dualMap.symm))
  intro v
  change mark8 _ = mark8 (transform g (chr (dualVector ((chr v).comp e.symm.toLinearMap))))
  rw [dual_right,affine_transform e a h]
  rcases sign_options (chr v a) with t|t
  · rw [t,one_mul]
  rw [t,neg_one_mul]
  unfold mark8
  split_ifs <;> omega

/-- The packed signs agree with the function at all 512 inputs. -/
def Matches (p : ℕ) (f : V → ℤ) :=
  ∀ t : Fin 512, signAt p t.val=f (readCube 9 t.val)

theorem match_coeff {p : ℕ} {f : V → ℤ} (h : Matches p f) (t : ℕ) :
    coeff p t 9 0=transform f (chr (readCube 9 t)) := by
  rw [coeff_eq]
  apply sum_congr rfl
  intro x _
  obtain ⟨i,rfl⟩ := listV.surjective x
  change signAt p (0+address 9 (readCube 9 i.val))*_ = _
  rw [zero_add,read_right,h]
  rfl

open scoped Classical in
theorem match_sum {p : ℕ} {f : V → ℤ} (h : Matches p f) :
    coeff p 0 9 0=∑ x, f x := by
  rw [match_coeff h]
  have z : readCube 9 0=0 := by funext; simp [readCube]
  simp [z,transform,chr,bitSign]

open scoped Classical in
theorem match_score {p : ℕ} {f : V → ℤ} (h : Matches p f) : score f = hits p 512 := by
  have count (n : ℕ) : hits p n=∑ j ∈ range n, mark8 (coeff p j 9 0) := by
    induction n with
    | zero => simp [hits]
    | succ n ih => rw [hits,sum_range_succ,ih]
  rw [count,← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv listV
  intro j
  rw [match_coeff h]
  rfl

end LeanPool.BinaryThreeWeight.Unrestricted.Four
