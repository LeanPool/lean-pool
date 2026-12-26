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

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinate character sums and bounds for binary subspaces of arbitrary length. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes
open Finset

open scoped Classical in
/-- The integer sign character on a binary symbol. -/
private def sign (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

private theorem sign_add : ∀ u v : ZMod 2, sign (u + v) = sign u * sign v := by decide

open scoped Classical in
private theorem orthogonal {G : Type*} [AddCommGroup G] [Fintype G] (f : G →+ ZMod 2) :
    ∑ x, sign (f x) = if ∀ x, f x = 0 then (Fintype.card G : ℤ) else 0 := by
  classical
  split_ifs with h
  · simp [h, sign]
  · obtain ⟨u, hu⟩ := Classical.not_forall.mp h
    have perm := Equiv.sum_comp (Equiv.addRight u) (fun x => sign (f x))
    have neg (x : G) : sign (f (x+u)) = -sign (f x) := by
      rw [map_add, sign_add, show sign (f u) = -1 by simp [sign, hu]]
      ring
    change (∑ x, sign (f (x + u))) = ∑ x, sign (f x) at perm
    simp only [neg, Finset.sum_neg_distrib] at perm
    omega

end LeanPool.ShortBinaryCodes

namespace LeanPool.ShortBinaryCodes.General
open Finset
noncomputable section
variable {n : ℕ}
/-- A binary linear code of length `n`. -/
abbrev Space (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)
open scoped Classical in
/-- Number of nonzero entries in a binary word. -/
def wt (w : Fin n → ZMod 2) : ℕ := (univ.filter fun i => w i ≠ 0).card
variable (C : Space n)
/-- An additive coordinate functional on the code. -/
private def col (i : Fin n) : C →+ ZMod 2 where
  toFun x := x.val i
  map_zero' := rfl
  map_add' _ _ := rfl
open scoped Classical in
/-- Sum of the signs of the entries of a codeword. -/
private def F (x : C) : ℤ := ∑ i, sign (x.val i)
open scoped Classical in
private theorem F_eq (x : C) : F C x = n - 2 * (wt x.val : ℤ) := by
  have bit (i : Fin n) : sign (x.val i) = 1 - (if x.val i ≠ 0 then 2 else 0 : ℤ) := by
    by_cases h : x.val i = 0 <;> simp [sign,h]
  simp only [F, bit, sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin, wt]
  ring

open scoped Classical in
/-- Lower bound for the quadratic fluctuation using opposite ordered pairs. -/
private theorem fluctuation [Fintype C] (b : ℤ) :
    (Fintype.card C : ℤ) * (2*(n:ℤ)^2 - (b+1)^2) ≤
      ∑ x : C, ((F C x)^4 - 2*b*(F C x)^2) := by
  let I := Fin n × Fin n
  let v := fun i : I => col C i.1 + col C i.2
  let s := univ.filter fun i => v i ≠ 0
  let a : ℤ := (univ.filter fun i => v i = 0).card
  let N : ℤ := Fintype.card C
  let r (x : C) : ℤ := ∑ i ∈ s, sign (v i x)
  have allpairs : a + s.card = (n:ℤ)^2 := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => v i = 0)
    have h' := congrArg Nat.cast (α := ℕ) (β := ℤ) h
    simpa [a,s,I,sq] using h'
  have wave (x : C) : (F C x)^2 = a + r x := by
    have t := sum_filter_add_sum_filter_not (s := (univ : Finset I)) (fun i => v i = 0)
      (fun i => sign (v i x))
    have h (i) (hi : i ∈ univ.filter fun i => v i = 0) : sign (v i x) = 1 := by
      rw [(mem_filter.mp hi).2]
      rfl
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one] at t
    change a + r x = _ at t
    rw [t]
    simp only [I, Fintype.sum_prod_type,v,AddMonoidHom.add_apply,sign_add,col]
    simp only [F, sq, sum_mul, mul_sum, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [sum_comm]
  have orth (l : C →+ ZMod 2) : ∑ x, sign (l x) = if l = 0 then N else 0 := by
    have eq : (∀ x, l x = 0) ↔ l = 0 := ⟨fun h => AddMonoidHom.ext h, by rintro rfl; intro; rfl⟩
    simp only [orthogonal,eq,N]
  have av : ∑ x : C, r x = 0 := by
    unfold r
    rw [sum_comm]
    exact sum_eq_zero (fun i hi => (orth _).trans (ite_eq_right (mem_filter.mp hi).2))
  have pos : N * (2*s.card) ≤ ∑ x : C, (r x)^2 := by
    have row (x) : (r x)^2 = ∑ i ∈ s, ∑ j ∈ s, sign ((v i + v j) x) := by
      simp only [r,sq,AddMonoidHom.add_apply,sign_add,← sum_mul,← mul_sum]
    simp_rw [row]
    rw [sum_comm]
    have expand : N * (2*s.card) = ∑ _i ∈ s, 2*N := by simp; ring
    rw [expand]
    apply sum_le_sum
    intro i hi
    rw [sum_comm]
    have opp : v i.swap = v i := add_comm _ _
    have diff : i ≠ i.swap := by
      intro he
      have hh : i.1 = i.2 := congrArg Prod.fst he
      apply (mem_filter.mp hi).2
      apply AddMonoidHom.ext
      intro x
      change col C i.1 x + col C i.2 x = 0
      rw [hh]
      exact (by decide : ∀ a : ZMod 2, a+a=0) _
    have sub : ({i,i.swap} : Finset I) ⊆ s := by
      have hs : i.swap ∈ s := mem_filter.mpr ⟨mem_univ _, by rw [opp]; exact (mem_filter.mp hi).2⟩
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact hi
      · exact hs
    have zero : v i + v i = 0 := by
      apply AddMonoidHom.ext
      intro x
      exact (by decide : ∀ a : ZMod 2, a+a=0) _
    simp_rw [orth]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => ?_))
    · simp [diff,opp,zero,two_mul]
    · split <;> simp [N]
  have row (x) : (F C x)^4 - 2*b*(F C x)^2 =
      (a^2-2*b*a) + (2*a-2*b)*r x + (r x)^2 := by
    rw [show 4 = 2*2 by decide,pow_mul,wave]
    ring
  simp_rw [row]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,av,sum_const,nsmul_eq_mul,card_univ]
  change N * _ ≤ N * _ + _ + _
  have nn : 0 ≤ N := by simp [N]
  nlinarith only [pos, mul_nonneg nn (sq_nonneg (a-b-1)),congrArg (fun z : ℤ => N*z) allpairs]

open scoped Classical in
theorem dimension_obstruction (b : ℤ)
    (hw : ∀ x : C, x ≠ 0 → (n:ℤ)-2 * (wt x.val : ℤ) = 0 ∨ ((n:ℤ)-2 * (wt x.val : ℤ)) ^ 2 = 2 * b) :
    (2:ℤ) ^ Module.finrank (ZMod 2) C * (2*(n:ℤ)^2-(b+1)^2) ≤
      (n:ℤ)^4 - 2*b*(n:ℤ)^2 := by
  let : Fintype C := Fintype.ofFinite C
  have row (x : C) : (F C x)^4 - 2*b*(F C x)^2 =
      if x = 0 then (n:ℤ)^4 - 2*b*(n:ℤ)^2 else 0 := by
    rw [F_eq]
    by_cases h : x = 0
    · subst x; simp [wt]
    rw [ite_eq_right h]
    rcases hw x h with e|e
    · simp [e]
    · rw [show 4 = 2*2 by decide,pow_mul,e]; ring
  have h := fluctuation C b
  simp_rw [row] at h
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at h
  simpa using h

open scoped Classical in
theorem length32 (C : Space 32)
    (hw : ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20) :
    Module.finrank (ZMod 2) C ≤ 10 := by
  have h := dimension_obstruction C 32 (by
    intro x hx
    rcases hw x hx with e|e|e <;> norm_num [e])
  by_contra! high
  have lo : (2:ℤ)^11 ≤ 2^Module.finrank (ZMod 2) C :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at h lo
  linarith

open scoped Classical in
theorem length40 (C : Space 40)
    (hw : ∀ x : C, x ≠ 0 → wt x.val = 16 ∨ wt x.val = 20 ∨ wt x.val = 24) :
    Module.finrank (ZMod 2) C ≤ 10 := by
  have h := dimension_obstruction C 32 (by
    intro x hx
    rcases hw x hx with e|e|e <;> norm_num [e])
  by_contra! high
  have lo : (2:ℤ)^11 ≤ 2^Module.finrank (ZMod 2) C :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at h lo
  linarith
end
end LeanPool.ShortBinaryCodes.General
