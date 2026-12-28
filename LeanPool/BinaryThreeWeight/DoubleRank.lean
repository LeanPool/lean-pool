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

public import LeanPool.BinaryThreeWeight.SliceRank
public import LeanPool.BinaryThreeWeight.Slices
public import LeanPool.BinaryThreeWeight.DirectionSplit
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A candidate with a repeated column has larger absolute bias.
A two-moment bound on the marked radical suffices in this range. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Repeat
open Finset Bias Flats

open scoped Classical in
/-- Conditions on sign, differences, total and transform for the repeated-column case. -/
structure Data (g : V → ℤ) : Prop where
  zero : g 0 = 1
  pm : IsSign g
  cubic : ∀ u, IsQuad (diff g u)
  total : ∑ x, g x ≤ -216
  frequencies : ∀ l : Frequency, ∃ n : ℤ, 0 ≤ n ∧ transform g l = 72 - 32*n

namespace Data
variable {g : V → ℤ} (s : Data g)
include s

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
theorem large_values (u : V) (ne : u ≠ 0) (large : 64 < ac g u) :
    (ac g u = 128 ∧ Fintype.card (rad (diff g u)) = 32) ∨
    (ac g u = 256 ∧ Fintype.card (rad (diff g u)) = 128) := by
  have pos : ∑ x, diff g u x ≠ 0 := by change ac g u ≠ 0; omega
  have eq := quadratic_square (s.cubic u) (s.pm.diff_sign u) pos
  change (ac g u)^2 = _ at eq
  have dvd := (rad (diff g u)).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,card] at dvd
  have d := (s.cubic u).square_dvd
  rw [card] at d
  obtain ⟨r,hr⟩ := root32 d
  change ac g u = 32*r at hr
  rw [hr,mul_pow] at eq
  have re : (Fintype.card (rad (diff g u)) : ℤ) = 2*r^2 := by omega
  have rb := upper_ac s.pm u
  have div : (2*r^2 : ℤ) ∣ 512 := by
    rw [← re]
    exact_mod_cast dvd
  have finite : ∀ n : Fin 17, 2 < (n.val : ℤ) → 2*(n.val : ℤ)^2 ∣ 512 →
      n.val = 4 ∨ n.val = 8 ∨ n.val = 16 := by decide
  have cases := finite ⟨r.toNat,by omega⟩ (by dsimp; omega) (by
    dsimp; rw [Int.toNat_of_nonneg (by omega : 0 ≤ r)]; exact div)
  dsimp only at cases
  rcases cases with h|h|h
  · rw [show r = 4 by omega] at re
    left
    constructor <;> omega
  · rw [show r = 8 by omega] at re
    right
    constructor <;> omega
  exfalso
  apply aperiodic s u ne
  have e : ∑ x, (1-diff g u x) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,card,nsmul_eq_mul,← ac]
    omega
  have nn (x : V) : 0 ≤ 1 - diff g u x := by
    rcases s.pm.diff_sign u x with k|k <;> omega
  intro x
  have hx := (sum_eq_zero_iff_of_nonneg fun x _ => nn x).mp e x (mem_univ x)
  rw [diff] at hx
  rcases s.pm x with a|a <;> rw [a] at hx ⊢ <;> omega

open scoped Classical in
theorem mark : ∃ u : V, Marked g u 128 := by
  by_contra no
  have only (u : V) (ne : u ≠ 0) (large : 64 < ac g u) :
      ac g u = 128 ∧ Fintype.card (rad (diff g u)) = 32 :=
    (s.large_values u ne large).resolve_right (fun h => no ⟨u,ne,h⟩)
  have cap (u : V) (ne : u ≠ 0) : ac g u ≤ 128 := by
    by_contra! gt
    have := only u ne (by omega)
    omega
  have low := s.total
  have ex : ∃ u : V, u ≠ 0 ∧ 64 < ac g u := by
    by_contra! h
    have row (u : V) : ac g u ≤ 64 + if u = 0 then 448 else 0 := by
      by_cases z : u = 0
      · rw [ite_eq_left z]
        exact upper_ac s.pm u
      simpa [z] using h u z
    have a := sum_le_sum (s := univ) fun u _ => row u
    rw [ac_sum,sum_add_distrib] at a
    norm_num [card] at a
    have b := sq_nonneg ((∑ x, g x) + 216)
    rw [add_sq] at b
    omega
  obtain ⟨u,ne,large⟩ := ex
  obtain ⟨bias,size⟩ := only u ne large
  let H := rad (diff g u)
  have mem : u ∈ H := by
    refine ⟨1,fun x => ?_⟩
    rw [diff,diff,add_assoc,dbl,add_zero,mul_comm,mul_one]
  let v : H := ⟨u,mem⟩
  have vanish (x : V) (neg : diff g u x = -1) : mass H g x = 0 := by
    have shift (p : H) : onCoset H g x (p+v) = - onCoset H g x p := by
      obtain ⟨a,ha⟩ := p.property
      have sh : ∑ z, diff g u (z+p.val) = ∑ z, diff g u z :=
        Equiv.sum_comp (Equiv.addRight p.val) _
      simp_rw [ha] at sh
      rw [← sum_mul,← ac,bias] at sh
      have t := ha x
      rw [neg,show a = 1 by omega,mul_one,diff] at t
      change g (x+(p.val+u)) = -g (x+p.val)
      rw [← add_assoc]
      rcases s.pm (x+p.val) with h|h <;> rw [h] at t ⊢ <;> omega
    have sh : ∑ p : H, onCoset H g x (p+v) = ∑ p : H, onCoset H g x p :=
      Equiv.sum_comp (Equiv.addRight v) _
    simp only [shift,sum_neg_distrib] at sh
    unfold mass
    omega
  have point (x : V) :
      -44 * mass H g x ≤ (mass H g x)^2 + 242 * (1 + diff g u x) := by
    rcases s.pm.diff_sign u x with h|h
    · have b := sq_nonneg (mass H g x + 22)
      rw [add_sq] at b
      omega
    rw [vanish x h,h]
    decide
  change Fintype.card H = 32 at size
  have a := sum_le_sum (s := univ) fun x _ => point x
  rw [← mul_sum,mass_total size,sum_add_distrib,mass_square size,← mul_sum,
    sum_add_distrib,sum_const,card_univ,card,nsmul_eq_mul,← ac,bias] at a
  have row (p : H) : ac g p.val ≤ 128 + if p = 0 then 384 else 0 := by
    by_cases h : p = 0
    · rw [ite_eq_left h]
      exact upper_ac s.pm p.val
    rw [ite_eq_right h,add_zero]
    exact cap _ (fun e => h (Subtype.ext e))
  have b := sum_le_sum (s := univ) fun p _ => row p
  simp only [sum_add_distrib,sum_const,card_univ,size,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true] at b
  omega

end Data
end LeanPool.BinaryThreeWeight.Unrestricted.Repeat
