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

public import LeanPool.BinaryThreeWeight.SliceEnergy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A large radical slice forces flat restrictions. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Flats.Mark
open Finset Bias
variable {g : V → ℤ} {H : AddSubgroup V} {u : H} (s : Mark g H u)
include s

open scoped Classical in
theorem some_low : ∃ x : V, mass H g x < -16 := by
  by_contra! high
  have row (x : V) : -mass H g x ≤ 8 * (1 + diff g u.val x) := by
    rcases s.pm.diff_sign u.val x with h|h
    · have := high x
      omega
    rw [s.vanish x h,h]
    decide
  have e := sum_le_sum (s := univ) fun x _ => row x
  rw [sum_neg_distrib, mass_total s.size,s.total,← mul_sum,sum_add_distrib,
    sum_const,card_univ,card,nsmul_eq_mul,← ac,s.bias] at e
  norm_num at e

open scoped Classical in
theorem full_direction (lo : ∀ z, -24 ≤ mass H g z) :
    ∃ p : H, p ≠ 0 ∧ p ≠ u ∧ ∀ z, mass H (diff g p.val) z = 0 ∨
      mass H (diff g p.val) z = 32 ∨ mass H (diff g p.val) z = -32 := by
  obtain ⟨x,hx⟩ := s.some_low
  have pos : diff g u.val x = 1 := by
    rcases s.pm.diff_sign u.val x with h|h
    · exact h
    have := s.vanish x h
    omega
  have per (h : H) : onCoset H g x (h+u) = onCoset H g x h := by
    rw [s.shift,pos,mul_one]
  obtain ⟨p,nz,nu,hi⟩ := high_pair (f := onCoset H g x) (fun _ => s.pm _)
    s.size dblH s.ne per (lo x) hx
  rw [ac_onCoset] at hi
  exact ⟨p,nz,nu,big_quad s.size (s.pm.diff_sign p.val) (s.cubic p.val) (x := x) hi⟩

open scoped Classical in
theorem very_low : ∃ x : V, mass H g x < -24 := by
  by_contra! lo
  obtain ⟨p,nz,nu,vals⟩ := s.full_direction lo
  have row (x : V) : -128 * mass H g x ≤
      1024 * (1 + diff g u.val x) + (mass H (diff g p.val) x)^2 := by
    have a := lo x
    have b := s.lower x p
    have e := sq_nonneg (mass H (diff g p.val) x)
    rcases s.pm.diff_sign u.val x with h|h
    · rw [h]
      rcases vals x with k|k|k <;> rw [k] <;> norm_num <;> omega
    rw [s.vanish x h,h]
    omega
  have e := sum_le_sum (s := univ) fun x _ => row x
  rw [← mul_sum, mass_total s.size,s.total,sum_add_distrib,← mul_sum,
    sum_add_distrib,sum_const,card_univ,card,nsmul_eq_mul,← ac,s.bias] at e
  have b := s.energy nz nu
  omega

open scoped Classical in
theorem free_bound {p : H} (nz : p ≠ 0) (nu : p ≠ u) : ac g p.val ≤ 64 := by
  obtain ⟨x,hx⟩ := s.very_low
  have e := s.lower x p
  have d : 16 < mass H (diff g p.val) x := by omega
  have row (z : V) :
      32 * mass H (diff g p.val) z ≤ (mass H (diff g p.val) z)^2 := by
    have v := big_quad s.size (s.pm.diff_sign p.val) (s.cubic p.val) (x := x) d z
    change mass H (diff g p.val) z = 0 ∨ mass H (diff g p.val) z = 32 ∨
      mass H (diff g p.val) z = -32 at v
    rcases v with h|h|h <;> rw [h] <;> decide
  have a := sum_le_sum (s := univ) fun z _ => row z
  rw [← mul_sum,mass_total s.size,← ac] at a
  have b := s.energy nz nu
  omega

open scoped Classical in
theorem impossible : False := by
  have point (x : V) :
      -36 * mass H g x ≤ (mass H g x)^2 + 162 * (1 + diff g u.val x) := by
    rcases s.pm.diff_sign u.val x with h|h
    · have b := sq_nonneg (mass H g x + 18)
      rw [add_sq] at b
      omega
    rw [s.vanish x h,h]
    decide
  have a := sum_le_sum (s := univ) fun x _ => point x
  rw [← mul_sum,mass_total s.size,s.total,sum_add_distrib,mass_square s.size,
    ← mul_sum,sum_add_distrib,sum_const,card_univ,card,nsmul_eq_mul,← ac,s.bias] at a
  have row (p : H) : ac g p.val ≤
      64 + (if p=0 then 448 else 0) + (if p=u then 64 else 0) := by
    by_cases h : p = 0
    · rw [ite_eq_left h]
      have b := upper_ac s.pm p.val
      split <;> omega
    rw [ite_eq_right h]
    by_cases k : p = u
    · rw [ite_eq_left k,k,s.bias]
      decide
    rw [ite_eq_right k,add_zero,add_zero]
    exact s.free_bound h k
  have b := sum_le_sum (s := univ) fun p _ => row p
  simp only [sum_add_distrib,sum_const,card_univ,s.size,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true] at b
  omega

end LeanPool.BinaryThreeWeight.Unrestricted.Flats.Mark
