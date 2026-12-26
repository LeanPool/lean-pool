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

public import LeanPool.BinaryThreeWeight.FibreBasis
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.Ring

/-! Read the even Walsh sums in centre coordinates and impose the
original residue and upper bound before extending the coordinate basis. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias Slice

open scoped Classical in
theorem char_form {s : V → ℤ} (h : Ch s) : ∃ l : Frequency, ∀ z, s z = bitSign (l z) := by
  let t (z : V) : ZMod 2 := if s z = 1 then 0 else 1
  let l : Frequency := {
    toFun := t
    map_add' := by
      intro x y
      rcases h.1 x with a|a <;> rcases h.1 y with b|b <;>
        simp only [t, h.2, a, b] <;> decide
    map_smul' := by
      intro c x
      rcases bit_cases c with rfl|rfl <;> simp [t,h.zero] }
  refine ⟨l,fun z => ?_⟩
  change _ = bitSign (t z)
  rcases h.1 z with a|a <;> simp [t,a,bitSign]

open scoped Classical in
theorem bit_sum (f : Slice.Bit → ℤ) : ∑ x, f x = f 0 + f 1 := by
  have t : (univ : Finset Slice.Bit) = {0,1} := by decide
  rw [t,sum_insert (by decide),sum_singleton]

open scoped Classical in
theorem toggle {g : V → ℤ} {u : V} {a b : Frequency} (s : Spectrum g)
    (p : PlaneData g u a b) (z : V) :
    g z + g (z+u) = if tag a b z = 0 then 0 else 2 * g z := by
  have k : diff g u z = -1 ↔ tag a b z = 0 := by simpa [tag] using p.2.2.2.1 z
  rw [diff] at k
  simp only [← k]
  rcases s.pm z with d|d <;> rcases s.pm (z+u) with f|f <;>
    rw [d,f] <;> decide

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
variable {g : V → ℤ} {a b l : Frequency} {u p q : V}

open scoped Classical in
theorem chart_sum (s : Spectrum g) (d : PlaneData g u a b)
    (e : X × Y ≃+ subgroup a b l) (h : BasisOK a b l u p q) (t : X × Y) :
    (∑ i : B3, g (assemble e p q u (t,i))) =
      2 * (g (p + embed e t) + g (q + embed e t) + g (p+q+embed e t)) := by
  have pq := tag_indep _ _ h.np h.nq h.npq
  simp only [B3,Fintype.sum_prod_type,bit_sum,assemble,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,one_smul,zero_smul,add_zero]
  simp only [toggle s d,tag_add,embed_tag,zero_add,h.np,h.nq,pq,ite_true,ite_false]
  rw [add_comm (embed e t) p,add_comm (embed e t) q,add_right_comm p (embed e t) q]
  ring

variable [Fintype X] [Fintype Y]

open scoped Classical in
theorem constrain (s : Spectrum g) (d : PlaneData g u a b)
    (e : X × Y ≃+ subgroup a b l) (h : BasisOK a b l u p q)
    (n : Fintype.card X = 8) (m : Fintype.card Y = 8)
    {i : X → ℤ} {j : Y → ℤ} (ci : Ch i) (cj : Ch j) :
    ∃ k : ℤ, 0 ≤ k ∧
      2 * (coeff (fun z w => g (p+embed e (z,w))) i j +
           coeff (fun z w => g (q+embed e (z,w))) i j +
           coeff (fun z w => g (p+q+embed e (z,w))) i j) = 72-32*k := by
  let E := basisEquiv e h n m
  let r := fun v => i (E.symm v).1.1 * j (E.symm v).1.2
  have ch : Ch r := by
    constructor
    · intro v
      rcases ci.1 (E.symm v).1.1 with t|t <;> rcases cj.1 (E.symm v).1.2 with y|y <;> simp [r,t,y]
    intro v w
    simp only [r,map_add,Prod.fst_add,Prod.snd_add,ci.2,cj.2]
    ring
  obtain ⟨f,hf⟩ := char_form ch
  obtain ⟨k,hk,he⟩ := s.frequencies f
  refine ⟨k,hk,?_⟩
  rw [transform,← Equiv.sum_comp E.toEquiv (fun z => g z * bitSign (f z))] at he
  change (∑ t, g (E t) * bitSign (f (E t))) = 72-32*k at he
  simp only [← hf,r,AddEquiv.symm_apply_apply] at he
  rw [Fintype.sum_prod_type] at he
  have row (t : X × Y) : (∑ y : B3, g (E (t,y)) * (i t.1 * j t.2)) =
      2*(g (p+embed e t)+g (q+embed e t)+g (p+q+embed e t)) * (i t.1 * j t.2) := by
    rw [← sum_mul]
    exact congrArg (· * (i t.1 * j t.2)) (chart_sum s d e h t)
  simp_rw [row] at he
  rw [Fintype.sum_prod_type] at he
  rw [← he]
  simp only [coeff,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
