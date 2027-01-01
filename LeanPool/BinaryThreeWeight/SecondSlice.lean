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

public import LeanPool.BinaryThreeWeight.TableCentre
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The other two nonexceptional slices have rank-one mixed terms. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

/-- A multiplicative sign character taking the value negative one somewhere. -/
def NontrivialSign (a : X → ℤ) : Prop :=
  IsSign a ∧ (∀ x y, a (x+y) = a x * a y) ∧ ∃ x, a x = -1

open scoped Classical in
/-- Product of the two pole signs with the factor selected by `a x` and `b y`. -/
noncomputable def mixed (a : X → ℤ) (b : Y → ℤ) (x : X) (y : Y) :=
  pole x * pole y * (if a x = 1 then b y else -1)

open scoped Classical in
/-- A translate of the table has the mixed form for two nontrivial characters. -/
def Normal (r : X → Y → ℤ) : Prop :=
  ∃ (c : X) (d : Y) (a : X → ℤ) (b : Y → ℤ), NontrivialSign a ∧ NontrivialSign b ∧
    ∀ x y, r (c+x) (d+y) = mixed a b x y

omit [Fintype Y] in
open scoped Classical in
theorem Bi.index {B : X → Y → ℤ} (k : Bi B)
    (size : Fintype.card X = 8) (sz : Fintype.card k.leftKer = 4)
    (u : X) (v : Y) (e : B u v = -1) (x : X) :
    x ∈ k.leftKer ↔ B x v = 1 := by
  let a (z : X) := B z v
  have pm : IsSign a := fun z => k.pm z _
  have eq : ∑ x, a (x+u) = ∑ x, a x := Equiv.sum_comp (Equiv.addRight u) a
  simp only [a,k.addX,e,mul_neg_one,sum_neg_distrib] at eq
  have t := pm.total
  rw [size,show ∑ z, a z = 0 by unfold a; omega,plus] at t
  have ker : univ.filter (fun z => z ∈ k.leftKer) = univ.filter (fun z => a z = 1) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2 v⟩
    rw [← Fintype.card_subtype (fun z => z ∈ k.leftKer),sz]
    omega
  have r := show x ∈ univ.filter (fun z => z ∈ k.leftKer) ↔
      x ∈ univ.filter (fun z => a z = 1) by rw [ker]
  simpa only [mem_filter,mem_univ,true_and,a] using r

open scoped Classical in
theorem Tableau.normal {r : X → Y → ℤ} (T : Tableau r) : Normal r := by
  obtain ⟨x,b,hb⟩ := T.choose
  obtain ⟨B,k,rect⟩ := T.rectangle
  have t := T.expand rect hb
  have total : (∑ u, r (x+u) b * (if u ∈ k.leftKer then -6 else 2)) = -28 := by
    have eq := T.total
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun i => ∑ j, r i j)] at eq
    refine Eq.trans (sum_congr rfl ?_) eq
    intro i _
    change _ = ∑ y, r (x+i) y
    rw [← Equiv.sum_comp (Equiv.addLeft b) (r (x+i))]
    change _ = ∑ v, r (x+i) (b+v)
    simp only [t,← mul_sum,k.row T.right]
  obtain ⟨sz,u,hu,values⟩ := budget k.leftKer T.left (fun z => r (x+z) b)
    (fun z => T.sign _ _) total
  obtain ⟨v,hv⟩ := Classical.not_forall.mp (show ¬∀ v, B u v = 1 from hu)
  have neg := (k.pm u v).resolve_left hv
  have idx := k.index T.left sz u v neg
  refine ⟨x+u,b,fun z => B z v,B u,⟨fun _ => k.pm _ _,fun _ _ => k.addX _ _ _,u,neg⟩,
    ⟨k.pm u,k.addY u,v,neg⟩,?_⟩
  intro z y
  rw [add_assoc,t,values,mixed]
  have hh : u+z ∈ k.leftKer ↔ B z v = -1 := by
    rw [idx,k.addX,neg]; omega
  rcases k.pm z v with a|a
  · have eq : B z y = 1 := ((idx z).mpr a) y
    have out : u+z ∉ k.leftKer := fun h => by have := hh.mp h; omega
    rw [k.addX,eq,mul_one,ite_eq_left a]
    by_cases t : z = 0
    · subst z
      simp only [add_zero,or_true,ite_true,pole]; simp
    have ne : u+z ≠ u := fun e => t (add_left_cancel (e.trans (add_zero _).symm))
    simp [out,ne,t,pole]
  have inside := hh.mpr a
  have ne : z ≠ 0 := by intro e; rw [e,k.at_zero] at a; contradiction
  rw [show B (u+z) y = 1 from inside y,ite_eq_left (Or.inl inside)]
  by_cases gy : y = 0 <;> simp [pole,ne,a,gy]

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
