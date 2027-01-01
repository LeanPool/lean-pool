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

public import LeanPool.BinaryThreeWeight.Unrestricted
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The rank filter on nine-variable cubic signs. A quadratic with
nonzero bias is constant along each element of its polar radical. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

/-- Each binary vector is its own additive inverse. -/
theorem double (v : V) : v + v = 0 := by
  funext i
  exact (by decide : ∀ b : ZMod 2, b+b=0) (v i)

/-- The directions with constant multiplicative derivative of a sign. -/
def rad (g : V → ℤ) : AddSubgroup V where
  carrier := {u | ∃ k : ℤ, ∀ x, g (x+u) = g x * k}
  zero_mem' := ⟨1,fun x => by simp⟩
  add_mem' := by
    rintro u v ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,fun x => by rw [← add_assoc,hb,ha,mul_assoc]⟩
  neg_mem' := by
    intro u h
    rwa [show -u = u from neg_eq_of_add_eq_zero_right (double u)]

open scoped Classical in
private theorem biased_period {g : V → ℤ} (nz : ∑ x, g x ≠ 0)
    {u : V} (hu : u ∈ rad g) (x : V) : g (x+u) = g x := by
  obtain ⟨a,ha⟩ := hu
  have t : ∑ x, g (x+u) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight u) _
  simp_rw [ha] at t
  rw [← sum_mul] at t
  have e := mul_left_cancel₀ nz (t.trans (mul_one _).symm)
  rw [ha,e,mul_one]

open scoped Classical in
private theorem outside {g : V → ℤ} (quad : IsQuad g) (s : IsSign g)
    {u : V} (hu : u ∉ rad g) : ac g u = 0 := by
  obtain ⟨χ,t,add,e⟩ := quad u
  have nontrivial : ¬∀ x, χ x = 1 := by
    intro h
    apply hu
    refine ⟨diff g u 0,fun x => ?_⟩
    have w := e x
    rw [h,mul_one, diff] at w
    rcases s x with a|a <;> rw [a] at w ⊢ <;> omega
  obtain ⟨x,hx⟩ := Classical.not_forall.mp nontrivial
  have cancel : ∑ y, χ (y+x) = ∑ y, χ y := Equiv.sum_comp (Equiv.addRight x) _
  simp only [add,(t x).resolve_left hx,mul_neg_one,sum_neg_distrib] at cancel
  unfold ac
  conv_lhs => arg 2; ext y; rw [e y]
  rw [← mul_sum,show ∑ y, χ y = 0 by omega,mul_zero]

open scoped Classical in
theorem quadratic_square {g : V → ℤ} (quad : IsQuad g) (s : IsSign g)
    (nz : ∑ x, g x ≠ 0) :
    (∑ x, g x)^2 = 512 * (Fintype.card (rad g) : ℤ) := by
  have row (u : V) : ac g u = 512 * (if u ∈ rad g then 1 else 0) := by
    by_cases hu : u ∈ rad g
    · have one (x : V) : diff g u x = 1 := by
        unfold diff
        rw [biased_period nz hu]
        rcases s x with e|e <;> simp [e]
      simp [ac,one,hu]
    simp [outside quad s hu,hu]
  rw [← ac_sum]
  simp_rw [row]
  rw [← mul_sum,sum_boole,Fintype.card_subtype (fun x => x ∈ rad g)]

namespace Spectrum
variable {g : V → ℤ} (s : Spectrum g)
include s

open scoped Classical in
theorem correlation_square (u : V) (ne : ac g u ≠ 0) :
    (ac g u)^2 = 512 * (Fintype.card (rad (diff g u)) : ℤ) :=
  quadratic_square (s.cubic u) (s.pm.diff_sign u) ne

open scoped Classical in
theorem rank_filter (b : V → ℤ) (nn : ∀ u, 0 ≤ b u)
    (upper : ∀ u, 512 * (Fintype.card (rad (diff g u)) : ℤ) ≤ (b u) ^ 2) :
    33856 ≤ ∑ u, b u := by
  have row (u : V) : ac g u ≤ b u := by
    by_cases z : ac g u = 0
    · exact z.le.trans (nn u)
    have t := (s.correlation_square u z).le.trans (upper u)
    by_contra! h
    exact (not_lt.mpr t) (pow_lt_pow_left₀ h (nn u) (by decide))
  have t := sum_le_sum (s := univ) fun u _ => row u
  rw [ac_sum,s.total] at t
  exact t

open scoped Classical in
theorem large : ∃ u : V, u ≠ 0 ∧ 64 < ac g u := by
  by_contra! h
  have row (u : V) : ac g u ≤ 64 + if u = 0 then 448 else 0 := by
    by_cases z : u = 0
    · subst u
      have one (x : V) : diff g 0 x = 1 := by
        rcases s.pm x with e|e <;> simp [diff,e]
      norm_num [ac,one,card]
    simpa [z] using h u z
  have t := sum_le_sum (s := univ) fun u _ => row u
  rw [ac_sum,s.total,sum_add_distrib] at t
  norm_num [card] at t

open scoped Classical in
theorem aperiodic (u : V) (ne : u ≠ 0) : ¬∀ x, g (x+u) = g x := by
  intro per
  have nz : ∃ i : Fin 9, u i ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨i,hi⟩ := nz
  let l : Frequency := LinearMap.proj i
  have sign (x : V) : bitSign (l (x+u)) = -bitSign (l x) := by
    change bitSign (x i + u i) = -bitSign (x i)
    exact (by decide : ∀ a b : ZMod 2, b ≠ 0 → bitSign (a+b) = -bitSign a) _ _ hi
  have t : (∑ x, g (x+u) * bitSign (l (x+u))) = ∑ x, g x * bitSign (l x) :=
    Equiv.sum_comp (Equiv.addRight u) (fun x => g x * bitSign (l x))
  simp only [sign,per,mul_neg,sum_neg_distrib] at t
  obtain ⟨n,_,e⟩ := s.frequencies l
  unfold transform at e
  omega

open scoped Classical in
theorem small_radical_codimension :
    ∃ u : V, u ≠ 0 ∧ ((ac g u = 128 ∧ Fintype.card (rad (diff g u)) = 32) ∨
      (ac g u = 256 ∧ Fintype.card (rad (diff g u)) = 128)) := by
  obtain ⟨u,ne,large⟩ := s.large
  have eq := s.correlation_square u (by omega)
  have dvd := (rad (diff g u)).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,card] at dvd
  have le := Nat.le_of_dvd (by decide : 0 < 512) dvd
  have d := (s.cubic u).square_dvd
  rw [card] at d
  obtain ⟨r,hr⟩ := root32 d
  change ac g u = 32*r at hr
  rw [hr,mul_pow] at eq
  have re : (Fintype.card (rad (diff g u)) : ℤ) = 2*r^2 := by omega
  have rb : r ≤ 16 := by
    by_contra! big
    have h := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 17) big (n := 2)
    omega
  have q : (2*r^2 : ℤ) ∣ 512 := by
    rw [← re]
    exact_mod_cast dvd
  have finite : ∀ n : Fin 17, 2 < (n.val : ℤ) → 2*(n.val : ℤ)^2 ∣ 512 →
      n.val = 4 ∨ n.val = 8 ∨ n.val = 16 := by decide
  have cases := finite ⟨r.toNat,by omega⟩ (by dsimp; omega) (by
    dsimp; rw [Int.toNat_of_nonneg (by omega : 0 ≤ r)]; exact q)
  dsimp only at cases
  refine ⟨u,ne,?_⟩
  rcases cases with h|h|h
  · rw [show r = 4 by omega] at re
    left; constructor <;> omega
  · rw [show r = 8 by omega] at re
    right; constructor <;> omega
  have total : ∑ x, diff g u x = 512 := by change ac g u = 512; omega
  have all := (s.pm.diff_sign u).total
  rw [total,card] at all
  exfalso
  apply s.aperiodic u ne
  intro x
  have hx : diff g u x = 1 := by
    have e : univ.filter (fun y => diff g u y = 1) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,card]
      unfold plus at all
      omega
    exact (mem_filter.mp (e.symm ▸ mem_univ x : x ∈ univ.filter (fun y => diff g u y = 1))).2
  rw [diff] at hx
  rcases s.pm x with h|h <;> rw [h] at hx ⊢ <;> omega

end Spectrum
end LeanPool.BinaryThreeWeight.Unrestricted
