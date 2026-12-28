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

public import LeanPool.BinaryThreeWeight.CubicClasses.TwistBias
import all LeanPool.BinaryThreeWeight.Cubic64
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! There are only two sorted bias triples even without a spectrum hypothesis. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Twist
open Finset Bias

open scoped Classical in
theorem size : Fintype.card Six = 64 := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]; decide

theorem dbl (u : Six) : u+u = 0 := by
  funext i
  exact (by decide : ∀ a : Bit, a+a = 0) _

variable {f : Six → ℤ}

open scoped Classical in
theorem sixteen (pm : IsSign f) (quad : ∀ v, IsQuad (diff f v)) (v : Six) : 16 ∣ ac f v := by
  by_cases n : v = 0
  · subst v
    have e (x : Six) : diff f 0 x = 1 := by
      rcases pm x with h|h <;> simp [diff,h]
    unfold ac
    simp [e]
  have e (x : Six) : diff f v (x+v) = diff f v x := by
    rw [diff,diff,add_assoc,dbl,add_zero,mul_comm]
  have div := (quad v).periodic_square v n (dbl v) e
  rw [size] at div
  exact SmallCubic.div16 div

open scoped Classical in
theorem no_period (pm : IsSign f) (quad : ∀ v, IsQuad (diff f v))
    (res : (8 : ℤ) ∣ (∑ x, f x) - 4) (u : Six) (ne : u ≠ 0) :
    ¬∀ x, f (x+u)=f x := by
  intro per
  let s := Fintype.equivFin Six
  let k (x : Six) := if s x < s (x+u) then ac f x else 0
  have half (x : Six) : ac f x = k x + k (x+u) := by
    have inv : ac f (x+u) = ac f x := by simp only [ac,diff,← add_assoc,per]
    have lt : s x ≠ s (x+u) := s.injective.ne (by simpa using ne)
    simp only [k,inv,add_assoc,dbl,add_zero]
    rcases lt_or_gt_of_ne lt with l|l <;> simp [l,not_lt.mpr l.le]
  have div : 16 ∣ ∑ x, k x := by
    apply dvd_sum
    intro x _
    unfold k
    split
    · exact sixteen pm quad _
    exact dvd_zero _
  have perm : ∑ x, k (x+u) = ∑ x, k x := Equiv.sum_comp (Equiv.addRight u) _
  have t := ac_sum f
  simp_rw [half] at t
  rw [sum_add_distrib,perm] at t
  obtain ⟨a,ha⟩ := res
  rw [show ∑ x, f x = 8*a+4 by omega,
      show (8*a+4)^2 = 32*(2*a*a+2*a)+16 by ring] at t
  omega

open scoped Classical in
theorem lower (pm : IsSign f) (quad : ∀ v, IsQuad (diff f v))
    (res : (8 : ℤ) ∣ (∑ x, f x) - 4) : -36 ≤ ∑ x, f x := by
  by_contra! low
  have far : ∑ x, f x ≤ -44 := by omega
  have row (u : Six) : ac f u = 32 + if u=0 then 32 else 0 := by
    by_cases ne : u=0
    · subst u
      have e (x : Six) : diff f 0 x = 1 := by
        rcases pm x with h|h <;> simp [diff,h]
      unfold ac
      norm_num [e,size]
    rw [ite_eq_right ne,add_zero]
    have t (x : Six) : -1 - f x - f (x+u) ≤ diff f u x := by
      rcases pm x with a|a <;> rcases pm (x+u) with b|b <;> rw [diff,a,b] <;> decide
    have le := sum_le_sum (s := univ) fun x _ => t x
    have eq : ∑ x, f (x+u) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight u) _
    rw [sum_sub_distrib,sum_sub_distrib,eq,sum_const,card_univ,size,nsmul_eq_mul] at le
    have pos : 24 ≤ ac f u := by unfold ac; omega
    have nc : ∃ x, diff f u x ≠ diff f u 0 := by
      by_contra! c
      have pos0 : diff f u 0 = 1 := by
        unfold ac at pos
        simp_rw [c] at pos
        rw [sum_const,card_univ,size,nsmul_eq_mul] at pos
        rcases pm.diff_sign u 0 with a|a <;> omega
      apply no_period pm quad res u ne
      intro x
      have z := (c x).trans pos0
      rcases pm x with a|a <;> rw [diff,a] at z <;> omega
    obtain ⟨x,hx⟩ := nc
    have cap := (quad u).small (pm.diff_sign u) x hx
    rw [size] at cap
    have := sixteen pm quad u
    unfold ac at *
    omega
  have r := ac_sum f
  simp_rw [row] at r
  norm_num [sum_add_distrib,size] at r
  have b : ∑ x, f x ≤ -46 := by
    by_contra! se
    rw [show ∑ x, f x = -44 by omega] at r
    contradiction
  have lo : (46:ℤ)*46 ≤ (∑ x, f x)^2 := by
    have h : (46:ℤ) ≤ -(∑ x, f x) := by omega
    exact (mul_self_le_mul_self (by decide : (0:ℤ) ≤ 46) h).trans_eq (by ring)
  omega

open scoped Classical in
theorem triples {g h : Six → ℤ} (sf : IsSign f) (sg : IsSign g) (sh : IsSign h)
    (cf : ∀ u, IsQuad (diff f u)) (cg : ∀ u, IsQuad (diff g u)) (ch : ∀ u, IsQuad (diff h u))
    (fg : IsQuad (fun x => f x * g x)) (fh : IsQuad (fun x => f x * h x))
    (ord : (∑ x, f x) ≤ ∑ x, g x) (ord' : (∑ x, g x) ≤ ∑ x, h x)
    (total : (∑ x, f x) + (∑ x, g x) + (∑ x, h x) = -92) :
    (∑ x, f x) = -36 ∧ (((∑ x, g x) = -36 ∧ (∑ x, h x) = -20) ∨
      ((∑ x, g x) = -28 ∧ (∑ x, h x) = -28)) := by
  have a := congruent sf cf sg fg
  have b := congruent sf cf sh fh
  have r := lower sf cf (by omega)
  have t := lower sg cg (by omega)
  have u := lower sh ch (by omega)
  omega

end LeanPool.BinaryThreeWeight.Unrestricted.Twist
