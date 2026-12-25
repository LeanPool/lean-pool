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

public import LeanPool.BinaryThreeWeight.DoublePlane
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Vanishing columns force the negative amplitude at every mark. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Repeat
open Finset Bias Flats

open scoped Classical in
/-- A normalized sign function with quadratic differences satisfying the amplitude identity. -/
structure Square (g : V → ℤ) (A : Generator) : Prop where
  zero : g 0 = 1
  pm : IsSign g
  cubic : ∀ v, IsQuad (diff g v)
  eq : ∀ x, (amplitude A x)^2 = 32 - 32*g x + if x = 0 then 2304 else 0

/-- The generator has two distinct columns that vanish on every input. -/
def TwoZeros (A : Generator) :=
  ∃ i j : Position, i < j ∧ (∀ x, A x i = 0) ∧ (∀ x, A x j = 0)

open scoped Classical in
/-- Indicator that column `i` vanishes on `u`. -/
def keep (A : Generator) (u : V) (i : Position) : ℤ := if A u i = 0 then 1 else 0

/-- Sum of the amplitudes at `x` and `x + u`. -/
def both (A : Generator) (u x : V) := amplitude A x + amplitude A (x+u)

open scoped Classical in
theorem both_eq (A : Generator) (u x : V) :
    both A u x = ∑ i, 2 * keep A u i * bitSign (A x i) := by
  unfold both amplitude
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_add,Pi.add_apply]
  exact (by decide : ∀ a b : ZMod 2, bitSign a + bitSign (a+b) =
    2 * (if b = 0 then 1 else 0) * bitSign a) (A x i) (A u i)

theorem amp_zero (A : Generator) : amplitude A 0 = 48 := by
  simp [amplitude,bitSign]

open scoped Classical in
theorem both_positive {G : Type} [AddCommGroup G] [Fintype G]
    (A : Generator) (u : V) (e : G →+ V) : 0 ≤ ∑ x, both A u (e x) := by
  simp_rw [both_eq]
  rw [sum_comm]
  apply sum_nonneg
  intro i _
  rw [← mul_sum]
  have h : 0 ≤ ∑ x, bitSign (A (e x) i) := by
    let f := (LinearMap.proj i : Word →ₗ[ZMod 2] ZMod 2).toAddMonoidHom.comp
      (A.toAddMonoidHom.comp e)
    change 0 ≤ ∑ x, sign (f x)
    rw [orthogonal]
    split <;> omega
  exact mul_nonneg (by unfold keep; split <;> decide) h

open scoped Classical in
theorem many {A : Generator} (z : TwoZeros A) (u : V)
    (pos : amplitude A u = 8) (H : AddSubgroup V) (size : Fintype.card H = 128) :
    14848 ≤ ∑ x : H, (both A u x.val)^2 := by
  obtain ⟨r,s,rs,hr,hs⟩ := z
  let k := keep A u
  have count : ∑ i, k i = 28 := by
    have e := both_eq A u 0
    simp only [both,amp_zero,zero_add,pos,map_zero,Pi.zero_apply,
      show bitSign 0 = 1 by rfl,mul_one,← mul_sum] at e
    unfold k
    omega
  let b (x : H) (i : Position) := 2 * k i * bitSign (A x.val i)
  have step (i j : Position) : (if i=j then 512*k i else 0) +
      (if j=s then (if i=r then 512 else 0) else 0) ≤ ∑ x : H, b x i * b x j := by
    by_cases ij : i = j
    · subst j
      have pair (x : H) : b x i * b x i = 4 * k i := by
        unfold b k keep
        have pm := (by decide : ∀ a : ZMod 2, bitSign a = 1 ∨ bitSign a = -1) (A x.val i)
        rcases pm with h|h <;> rw [h] <;> split <;> decide
      simp_rw [pair]
      rw [sum_const,card_univ,size,nsmul_eq_mul]
      split_ifs <;> first
        | omega
        | exact (rs.ne ((show i = r by assumption).symm.trans (show i = s by assumption))).elim
    rw [ite_eq_right ij]
    by_cases eq : i = r ∧ j = s
    · obtain ⟨rfl,rfl⟩ := eq
      norm_num [b,k,keep,hr,hs,bitSign,size]
    have left : (if j=s then (if i=r then (512:ℤ) else 0) else 0) = 0 := by
      split_ifs <;> first | rfl | exact (eq ⟨by assumption,by assumption⟩).elim
    rw [left,zero_add]
    let f := ((LinearMap.proj i : Word →ₗ[ZMod 2] ZMod 2) +
      LinearMap.proj j).toAddMonoidHom.comp (A.toAddMonoidHom.comp H.subtype)
    have val (x : H) : b x i * b x j = 4*k i*k j * sign (f x) := by
      change _ = 4*k i*k j * sign (A x.val i + A x.val j)
      rw [sign_add]
      unfold b bitSign sign
      ring
    simp_rw [val]
    rw [← mul_sum,orthogonal]
    apply mul_nonneg
    · unfold k keep
      split_ifs <;> decide
    split <;> omega
  have bnd := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => step i j
  simp only [sum_add_distrib,sum_ite_eq',sum_ite_eq,
    mem_univ,ite_true,← mul_sum,count] at bnd
  have expand (x : H) : (both A u x.val)^2 = ∑ i, ∑ j, b x i * b x j := by
    rw [both_eq,sq]
    simp only [← mul_sum,← sum_mul,b,k]
  simp_rw [expand]
  rw [sum_comm]
  have e (i : Position) : ∑ x : H, ∑ j, b x i * b x j = ∑ j, ∑ x : H, b x i * b x j :=
    sum_comm
  simp_rw [e]
  exact bnd

variable {g : V → ℤ} {A : Generator}
open scoped Classical in
theorem marked_amp (s : Data g) (q : Square g A) (z : TwoZeros A) {u : V} (m : Marked g u 128) :
    amplitude A u = -8 := by
  have k := q.eq u
  rw [s.rank_two_negative m,ite_eq_right m.1] at k
  have h : (amplitude A u)^2 = (8:ℤ)^2 := k
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with pos | neg
  · let H := rad (diff g u)
    have sz : Fintype.card H = 128 := m.2.2
    have mem : u ∈ H := (s.rank_two_radical m u).mp (by
      rw [diff,dbl,s.zero,s.rank_two_negative m,mul_one])
    let v : H := ⟨u,mem⟩
    have row (x : H) : (both A u x.val)^2 ≤
        64 + (if x=0 then 3072 else 0) + (if x=v then 3072 else 0) := by
      by_cases zero : x = 0
      · subst x
        simp only [both,AddSubgroup.coe_zero,amp_zero,zero_add,pos,ite_true]
        split <;> decide
      rw [ite_eq_right zero]
      by_cases eq : x = v
      · rw [ite_eq_left eq,eq]
        change (amplitude A u + amplitude A (u+u))^2 ≤ _
        rw [dbl,amp_zero,pos]
        decide
      rw [ite_eq_right eq]
      have a := q.eq x.val
      have b := q.eq (x.val+u)
      rw [ite_eq_right (show x.val ≠ 0 from fun e => zero (Subtype.ext e))] at a
      rw [ite_eq_right (neq_sum (fun e => eq (Subtype.ext e)))] at b
      have d := (s.rank_two_radical m x.val).mpr x.property
      rw [diff] at d
      unfold both
      rw [add_sq,show 2*amplitude A x.val * amplitude A (x.val+u) =
        2*(amplitude A x.val * amplitude A (x.val+u)) by ring]
      rcases s.pm x.val with e|e <;> rcases s.pm (x.val+u) with f|f <;>
        rw [e,f] at d <;> try contradiction
      · rw [e] at a
        have eq0 := sq_eq_zero_iff.mp (show (amplitude A x.val)^2 = 0 by omega)
        rw [f] at b
        rw [eq0,zero_mul]
        omega
      · rw [f] at b
        have eq0 := sq_eq_zero_iff.mp (show (amplitude A (x.val+u))^2 = 0 by omega)
        rw [e] at a
        rw [eq0,mul_zero]
        omega
    have le := sum_le_sum (s := univ) fun x _ => row x
    simp only [sum_add_distrib,sum_const,card_univ,sz,nsmul_eq_mul,sum_ite_eq',
      mem_univ,ite_true] at le
    have := many z u pos H sz
    omega
  exact neg

end LeanPool.BinaryThreeWeight.Unrestricted.Repeat
