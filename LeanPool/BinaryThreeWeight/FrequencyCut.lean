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

public import LeanPool.BinaryThreeWeight.PlaneBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A classification fork. Either there is a distinguished rank-two
plane with exactly one collapsed pair, or at least ten directions
have rank four and positive correlation 128. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

namespace Spectrum
variable {g : V → ℤ} (s : Spectrum g)
include s

open scoped Classical in
/-- Pointwise form of the numerical step of `Radical.small_radical_codimension`. -/
theorem at_large (u : V) (ne : u ≠ 0) (large : 64 < ac g u) :
    Marked g u 32 ∨ Marked g u 128 := by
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
  rcases cases with h|h|h
  · rw [show r = 4 by omega] at re
    exact .inl ⟨ne,show ac g u = 128 by omega,by omega⟩
  · rw [show r = 8 by omega] at re
    exact .inr ⟨ne,show ac g u = 256 by omega,by omega⟩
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

open scoped Classical in
theorem ten (small : ∀ u, ¬Marked g u 128) :
    10 ≤ (univ.filter (fun u => Marked g u 32)).card := by
  have row (u : V) : ac g u ≤ 64 + (if u = 0 then 448 else 0) +
      (if Marked g u 32 then 64 else 0) := by
    by_cases he : u = 0
    · subst u
      have one (x : V) : diff g 0 x = 1 := by
        rcases s.pm x with e|e <;> simp [diff,e]
      rw [ac]
      simp only [one,sum_const,card_univ,card,nsmul_eq_mul,ite_true]
      split <;> norm_num
    by_cases big : 64 < ac g u
    · have h := (s.at_large u he big).resolve_right (small u)
      have z : ac g u = 128 := h.2.1
      rw [ite_eq_left h,ite_eq_right he,z]
      decide
    split_ifs <;> omega
  have t := sum_le_sum (s := univ) fun u _ => row u
  rw [ac_sum,s.total,sum_add_distrib,sum_add_distrib] at t
  norm_num [card] at t
  rw [← sum_filter,sum_const,nsmul_eq_mul] at t
  omega

end Spectrum

open scoped Classical in
theorem PlaneData.pairs_one {g : V → ℤ} {u : V} {a b : Frequency}
    (p : PlaneData g u a b) {A : Generator} (h : Lift g A) :
    pairs A a + pairs A b + pairs A (a+b) = 1 := by
  have l := h.spectrum_eq a
  have r := h.spectrum_eq b
  have t := h.spectrum_eq (a+b)
  obtain ⟨x,hx,hx'⟩ := p.1 1 0
  obtain ⟨y,_,hy⟩ := p.1 0 1
  have ne : a ≠ 0 := by intro z; simp [z] at hx
  have nf : b ≠ 0 := by intro z; simp [z] at hy
  have ng : a+b ≠ 0 := by
    intro z
    have v := DFunLike.congr_fun z x
    rw [LinearMap.add_apply,hx,hx',add_zero] at v
    exact one_ne_zero v
  rw [ite_eq_right ne] at l
  rw [ite_eq_right nf] at r
  rw [ite_eq_right ng] at t
  rcases p.2.2.2.2 with h|h|h <;> omega

open scoped Classical in
/-- No direction is marked at 128 and at least ten directions are marked at 32. -/
def ManyFour (g : V → ℤ) : Prop :=
  (∀ u, ¬Marked g u 128) ∧ 10 ≤ (univ.filter (fun u => Marked g u 32)).card

/-- Coverage for a marked plane whose three pair counts sum to one. -/
def ClassifyPlane : Prop :=
  ∀ (g : V → ℤ) (A : Generator), Spectrum g → Lift g A → ∀ u a b,
    Marked g u 128 → PlaneData g u a b →
    pairs A a + pairs A b + pairs A (a+b) = 1 → Covered g

/-- Coverage under the condition on the number of directions marked at 32. -/
def ClassifyFour : Prop :=
  ∀ (g : V → ℤ) (A : Generator), Spectrum g → Lift g A → ManyFour g → Covered g

open scoped Classical in
theorem reduce_classification (plane : ClassifyPlane) (four : ClassifyFour)
    {g : V → ℤ} {A : Generator} (s : Spectrum g) (h : Lift g A) : Covered g := by
  by_cases k : ∀ u, ¬Marked g u 128
  · exact four g A s h ⟨k,s.ten k⟩
  push Not at k
  obtain ⟨u,m⟩ := k
  obtain ⟨a,b,d⟩ := s.rank_two_plane m
  exact plane g A s h u a b m d (d.pairs_one h)

end LeanPool.BinaryThreeWeight.Unrestricted
