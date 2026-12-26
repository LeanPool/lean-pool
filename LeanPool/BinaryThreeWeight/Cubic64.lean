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

public import LeanPool.BinaryThreeWeight.RankTwo
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A slice of size 64 and total -36 has 14 positives. Every nontrivial
correlation is 16 or 32. The larger value occurs exactly 14 times.
Only the cubic derivative condition and exponent two are used. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

variable {G : Type} [AddCommGroup G] [Fintype G]

open scoped Classical in
/-- A sign function of sum `-36` with quadratic differences on a group of 64 elements. -/
structure SmallCubic (f : G → ℤ) : Prop where
  size : Fintype.card G = 64
  dbl : ∀ v : G, v+v = 0
  pm : IsSign f
  quad : ∀ v, IsQuad (diff f v)
  total : ∑ x, f x = -36

namespace SmallCubic
variable {f : G → ℤ} (h : SmallCubic f)

private theorem div16 {a : ℤ} (d : 128 ∣ a ^ 2) : 16 ∣ a := by
  obtain ⟨b,rfl,k⟩ := sq_step (m := 32) d
  have := root8 k
  omega

include h

theorem fourteen : plus f = 14 := by
  have t := h.pm.total
  rw [h.total,h.size] at t
  omega

open scoped Classical in
theorem positive (u : G) : 8 ≤ ac f u := by
  have t (x : G) : -1 - f x - f (x+u) ≤ diff f u x := by
    rcases h.pm x with a|a <;> rcases h.pm (x+u) with b|b <;> rw [diff,a,b] <;> decide
  have le := sum_le_sum (s := univ) fun x _ => t x
  have eq : ∑ x, f (x+u) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight u) _
  rw [sum_sub_distrib,sum_sub_distrib,eq,h.total,sum_const,card_univ,h.size,nsmul_eq_mul] at le
  unfold ac
  omega

open scoped Classical in
theorem aperiodic (u : G) (ne : u ≠ 0) : ¬∀ x, f (x+u) = f x := by
  intro per
  have d (v : G) : 16 ∣ ac f v := by
    have e (x : G) : diff f v (x+u) = diff f v x := by
      rw [diff,diff,per,add_right_comm,per]
    have div := (h.quad v).periodic_square u ne (h.dbl u) e
    rw [h.size] at div
    exact div16 div
  let s := Fintype.equivFin G
  let k (x : G) := if s x < s (x+u) then ac f x else 0
  have half (x : G) : ac f x = k x + k (x+u) := by
    have inv : ac f (x+u) = ac f x := by simp only [ac,diff,← add_assoc,per]
    have lt : s x ≠ s (x+u) := s.injective.ne (by simpa using ne)
    simp only [k,inv,add_assoc,h.dbl,add_zero]
    rcases lt_or_gt_of_ne lt with l|l <;> simp [l,not_lt.mpr l.le]
  have div : 16 ∣ ∑ x, k x := by
    apply dvd_sum
    intro x _
    unfold k
    split
    · exact d _
    exact dvd_zero _
  have perm : ∑ x, k (x+u) = ∑ x, k x := Equiv.sum_comp (Equiv.addRight u) _
  have t := ac_sum f
  simp_rw [half] at t
  rw [sum_add_distrib,perm,h.total] at t
  norm_num at t
  omega

open scoped Classical in
theorem profile {u : G} (ne : u ≠ 0) : ac f u = 16 ∨ ac f u = 32 := by
  have pos := h.positive u
  have e (x : G) : diff f u (x+u) = diff f u x := by
    rw [diff,diff,add_assoc,h.dbl,add_zero,mul_comm]
  have div := (h.quad u).periodic_square u ne (h.dbl u) e
  rw [h.size] at div
  have dt : 16 ∣ ac f u := div16 div
  have nc : ∃ x, diff f u x ≠ diff f u 0 := by
    by_contra! eq
    have pos0 : diff f u 0 = 1 := by
      unfold ac at pos
      simp_rw [eq] at pos
      rw [sum_const,card_univ,h.size,nsmul_eq_mul] at pos
      rcases h.pm.diff_sign u 0 with t|t <;> omega
    apply h.aperiodic u ne
    intro x
    have p := (eq x).trans pos0
    rcases h.pm x with t|t <;> rw [diff,t] at p <;> omega
  obtain ⟨x,hx⟩ := nc
  have le := (h.quad u).small (h.pm.diff_sign u) x hx
  rw [h.size] at le
  unfold ac at *
  omega

open scoped Classical in
theorem count_high : (univ.filter (fun u => ac f u = 32)).card = 14 := by
  have row (u : G) : ac f u =
      16 + (if u = 0 then 48 else 0) + (if ac f u = 32 then 16 else 0) := by
    by_cases e : u = 0
    · subst u
      have one (x : G) : diff f 0 x = 1 := by
        rcases h.pm x with z|z <;> simp [diff,z]
      norm_num [ac,one,h.size]
    rcases h.profile e with a|a <;> simp [e,a]
  have eq : (∑ u, ac f u) = ∑ u, (16 + (if u = 0 then 48 else 0) +
      (if ac f u = 32 then 16 else 0)) := sum_congr rfl fun u _ => row u
  rw [ac_sum,h.total,sum_add_distrib,sum_add_distrib] at eq
  norm_num [h.size] at eq
  rw [← sum_filter,sum_const,nsmul_eq_mul] at eq
  omega

end SmallCubic
end LeanPool.BinaryThreeWeight.Unrestricted
