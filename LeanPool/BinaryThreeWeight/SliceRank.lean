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

public import LeanPool.BinaryThreeWeight.SliceBig
public import LeanPool.BinaryThreeWeight.Certificate
import Mathlib.Tactic.NormNum

/-! Every cubic sign of total −184 on the binary nine-space has a
positive rank-two derivative. No hypothesis on its Walsh spectrum. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

namespace Flats
variable {g : V → ℤ}

open scoped Classical in
theorem aperiodic (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (total : ∑ x, g x = -184) (u : V) (ne : u ≠ 0) :
    ¬∀ x, g (x+u) = g x := by
  intro per
  have nz : ∃ i : Fin 9, u i ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨i,hi⟩ := nz
  let l : Frequency := LinearMap.proj i
  let H : AddSubgroup V := l.ker.toAddSubgroup
  have swap (x : V) : x+u ∈ H ↔ x ∉ H := by
    change x i + u i = 0 ↔ x i ≠ 0
    exact (by decide : ∀ a b : ZMod 2, b ≠ 0 → (a+b = 0 ↔ a ≠ 0)) _ _ hi
  have half (f : V → ℤ) (inv : ∀ x, f (x+u) = f x) :
      ∑ x, f x = 2 * ∑ h : H, f h.val := by
    let k (x : V) := if x ∈ H then f x else 0
    have e (x : V) : f x = k x + k (x+u) := by
      by_cases a : x ∈ H <;> simp [k,swap,inv,a]
    have sh : ∑ x, k (x+u) = ∑ x, k x := Equiv.sum_comp (Equiv.addRight u) _
    conv_lhs => arg 2; ext x; rw [e x]
    rw [sum_add_distrib,sh,← two_mul]
    unfold k
    rw [← sum_filter,sum_subtype _ (fun x => show _ ↔ x ∈ H by simp) f]
  have size : Fintype.card H = 256 := by
    have e := half (fun _ => 1) (fun _ => rfl)
    simp only [sum_const,card_univ,card,nsmul_eq_mul,mul_one] at e
    omega
  let f (h : H) := g h.val
  have b : ∑ h, f h = -92 := by
    rw [half g per] at total
    unfold f
    omega
  have dv (p : H) : 32 ∣ ac f p := by
    by_cases z : p = 0
    · subst p
      have k (h : H) : diff f 0 h = 1 := by
        rcases s h.val with a|a <;> simp [diff,f,a]
      simp [ac,k,size]
    have d : IsQuad (diff f p) := (q p.val).restrict H
    have t := d.periodic_square p z (dblH p) (fun h => by
      rw [diff,diff,add_assoc,dblH,add_zero,mul_comm])
    rw [size] at t
    exact root32 t
  have k := dvd_sum (s := univ) fun p _ => dv p
  rw [ac_sum,b] at k
  norm_num at k

open scoped Classical in
theorem large_values (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (total : ∑ x, g x = -184) (u : V) (ne : u ≠ 0) (large : 64 < ac g u) :
    (ac g u = 128 ∧ Fintype.card (rad (diff g u)) = 32) ∨
    (ac g u = 256 ∧ Fintype.card (rad (diff g u)) = 128) := by
  have pos : ∑ x, diff g u x ≠ 0 := by change ac g u ≠ 0; omega
  have eq := quadratic_square (q u) (s.diff_sign u) pos
  change (ac g u)^2 = _ at eq
  have dvd := (rad (diff g u)).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,card] at dvd
  have d := (q u).square_dvd
  rw [card] at d
  obtain ⟨r,hr⟩ := root32 d
  change ac g u = 32*r at hr
  rw [hr,mul_pow] at eq
  have re : (Fintype.card (rad (diff g u)) : ℤ) = 2*r^2 := by omega
  have rb := upper_ac s u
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
  apply aperiodic s q total u ne
  have e : ∑ x, (1-diff g u x) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,card,nsmul_eq_mul,← ac]
    omega
  have nn (x : V) : 0 ≤ 1 - diff g u x := by
    rcases s.diff_sign u x with k|k <;> omega
  intro x
  have hx := (sum_eq_zero_iff_of_nonneg fun x _ => nn x).mp e x (mem_univ x)
  rw [diff] at hx
  rcases s x with a|a <;> rw [a] at hx ⊢ <;> omega

end Flats

open Flats

open scoped Classical in
theorem rank_two_exists (g : V → ℤ) (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (total : ∑ x, g x = -184) :
    ∃ u : V, u ≠ 0 ∧ ac g u = 256 ∧ Fintype.card (rad (diff g u)) = 128 := by
  by_contra no
  have only (u : V) (ne : u ≠ 0) (large : 64 < ac g u) :
      ac g u = 128 ∧ Fintype.card (rad (diff g u)) = 32 :=
    (large_values s q total u ne large).resolve_right (fun h => no ⟨u,ne,h⟩)
  have cap (u : V) (ne : u ≠ 0) : ac g u ≤ 128 := by
    by_contra! gt
    have := only u ne (by omega)
    omega
  have ex : ∃ u : V, u ≠ 0 ∧ 64 < ac g u := by
    by_contra! h
    have row (u : V) : ac g u ≤ 64 + if u = 0 then 448 else 0 := by
      by_cases z : u = 0
      · rw [ite_eq_left z]
        exact upper_ac s u
      simpa [z] using h u z
    have a := sum_le_sum (s := univ) fun u _ => row u
    rw [ac_sum,total,sum_add_distrib] at a
    norm_num [card] at a
  obtain ⟨u,ne,large⟩ := ex
  obtain ⟨bias,size⟩ := only u ne large
  let H := rad (diff g u)
  have mem : u ∈ H := by
    refine ⟨1,fun x => ?_⟩
    rw [diff,diff,add_assoc,dbl,add_zero,mul_comm,mul_one]
  let v : H := ⟨u,mem⟩
  have mark : Mark g H v := by
    refine ⟨s,q,total,cap,size,fun e => ne (congrArg Subtype.val e),bias,?_⟩
    intro p x
    obtain ⟨a,ha⟩ := p.property
    have sh : ∑ z, diff g u (z+p.val) = ∑ z, diff g u z :=
      Equiv.sum_comp (Equiv.addRight p.val) _
    simp_rw [ha] at sh
    rw [← sum_mul,← ac,bias] at sh
    change diff g u (x+p.val) = diff g u x
    rw [ha,show a = 1 by omega,mul_one]
  exact mark.impossible

open scoped Classical in
/-- Coverage for a direction with correlation 256 and a difference radical of size 128. -/
def RankTwoCoverage : Prop :=
  ∀ (g : V → ℤ), IsSign g → (∀ u, IsQuad (diff g u)) → ∑ x, g x = -184 →
    ∀ u : V, u ≠ 0 → ac g u = 256 → Fintype.card (rad (diff g u)) = 128 → Covered g

theorem coverage_of_rank_two (h : RankTwoCoverage) : Coverage := by
  intro g s q t
  obtain ⟨u,n,a,r⟩ := rank_two_exists g s q t
  exact h g s q t u n a r

end LeanPool.BinaryThreeWeight.Unrestricted
