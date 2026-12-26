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

open scoped Classical in
theorem sixteen_dvd (size : Fintype.card G = 64) (double : ∀ u : G, u + u = 0)
    (sign : IsSign f) (quad : ∀ u, IsQuad (diff f u)) (u : G) : 16 ∣ ac f u := by
  by_cases zero : u = 0
  · subst u
    rw [sign.ac_at_zero, size]
    decide
  have periodic (x : G) : diff f u (x + u) = diff f u x := by
    rw [diff, diff, add_assoc, double, add_zero, mul_comm]
  have square := (quad u).periodic_square u zero (double u) periodic
  rw [size] at square
  exact div16 square

include h

theorem fourteen : plus f = 14 := by
  have t := h.pm.total
  rw [h.total,h.size] at t
  omega

open scoped Classical in
theorem positive (u : G) : 8 ≤ ac f u := by
  have bound := h.pm.ac_lower u
  rw [h.size, h.total] at bound
  omega

open scoped Classical in
theorem aperiodic (u : G) (ne : u ≠ 0) : ¬∀ x, f (x+u) = f x := by
  intro period
  have square := periodic_square_dvd_of_ac (sixteen_dvd h.size h.dbl h.pm h.quad)
    u ne (h.dbl u) period
  rw [h.total] at square
  norm_num at square

open scoped Classical in
theorem profile {u : G} (ne : u ≠ 0) : ac f u = 16 ∨ ac f u = 32 := by
  have positive := h.positive u
  have divisor := sixteen_dvd h.size h.dbl h.pm h.quad u
  have bound := (h.quad u).ac_le_of_aperiodic h.pm (h.aperiodic u ne)
  rw [h.size] at bound
  omega

open scoped Classical in
theorem count_high : (univ.filter (fun u => ac f u = 32)).card = 14 := by
  have row (u : G) : ac f u =
      16 + (if u = 0 then 48 else 0) + (if ac f u = 32 then 16 else 0) := by
    by_cases e : u = 0
    · subst u
      norm_num [h.pm.ac_at_zero, h.size]
    rcases h.profile e with a|a <;> simp [e,a]
  have eq : (∑ u, ac f u) = ∑ u, (16 + (if u = 0 then 48 else 0) +
      (if ac f u = 32 then 16 else 0)) := sum_congr rfl fun u _ => row u
  rw [ac_sum,h.total,sum_add_distrib,sum_add_distrib] at eq
  norm_num [h.size] at eq
  rw [← sum_filter,sum_const,nsmul_eq_mul] at eq
  omega

end SmallCubic
end LeanPool.BinaryThreeWeight.Unrestricted
