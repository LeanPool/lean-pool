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

public import LeanPool.ShortBinaryCodes.Puncture17Cut
import all LeanPool.ShortBinaryCodes.Universal
import all LeanPool.ShortBinaryCodes.Residue19Moment
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Fourth moments exclude weights 14 and 16 after shortening.
A third moment gives the exact number of words of weight six. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Base17
open Finset Short19
noncomputable section

/-- Quartic test polynomial vanishing at weights 6, 8, 10 and 12. -/
private def quad (w : ℕ) : ℤ :=
  2 * (6 - (w : ℤ)) * (8 - (w : ℤ)) * (10 - (w : ℤ)) * (12 - (w : ℤ))

/-- Cubic test polynomial vanishing at weights 8, 10 and 12. -/
private def cube (w : ℕ) : ℤ :=
  4 * (8 - (w : ℤ)) * (10 - (w : ℤ)) * (12 - (w : ℤ))

open scoped Classical in
private theorem zero_moment (C : Space 17) [Fintype C]
    (he : ∀ x : C, 2 ∣ wt x.val) (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val)
    (hk : 8 ≤ Module.finrank (ZMod 2) C) (k : ℕ) (lo : 0 < k) (hi : k ≤ 4) :
    ∑ x : C, coeff univ x.val k = 0 := by
  unfold coeff
  rw [sum_comm]
  apply sum_eq_zero
  intro T hT
  have card := (mem_powersetCard.mp hT).2
  let f : C →+ ZMod 2 :=
    { toFun := fun x => ∑ i ∈ T, x.val i
      map_zero' := by simp
      map_add' := fun x y => by simp [sum_add_distrib] }
  have nz : ¬ ∀ x, f x = 0 := independent C he hd hk T (by omega) (by omega)
  change ∑ x : C, sign (f x) = 0
  rw [orthogonal,ite_eq_right nz]

open scoped Classical in
private theorem sums (C : Space 17) [Fintype C]
    (he : ∀ x : C, 2 ∣ wt x.val) (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val)
    (hk : 8 ≤ Module.finrank (ZMod 2) C) :
    (∑ x : C, quad (wt x.val)) = 11520 ∧ (∑ x : C, cube (wt x.val)) = 16896 := by
  have n : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,le_antisymm (rank_le C he hd) hk]
    decide
  have one := zero_moment C he hd hk 1 (by decide) (by decide)
  have two := zero_moment C he hd hk 2 (by decide) (by decide)
  have three := zero_moment C he hd hk 3 (by decide) (by decide)
  have four := zero_moment C he hd hk 4 (by decide) (by decide)
  have q (x : C) : quad (wt x.val) = 45 + 15 * coeff univ x.val 1 +
      15 * coeff univ x.val 2 + 3 * coeff univ x.val 3 + 3 * coeff univ x.val 4 := by
    obtain ⟨a,b,c,d⟩ := expansion C x
    norm_num only [Nat.cast_ofNat] at a b c d
    have h : 8 * (quad (wt x.val) - (45 + 15 * coeff univ x.val 1 +
        15 * coeff univ x.val 2 + 3 * coeff univ x.val 3 + 3 * coeff univ x.val 4)) = 0 := by
      unfold quad
      linear_combination -120*a - 60*b - 4*c - d
    omega
  have t (x : C) : cube (wt x.val) = 66 + 30 * coeff univ x.val 1 +
      9 * coeff univ x.val 2 + 3 * coeff univ x.val 3 := by
    obtain ⟨a,b,c,_⟩ := expansion C x
    norm_num only [Nat.cast_ofNat] at a b c
    have h : 4 * (cube (wt x.val) - (66 + 30 * coeff univ x.val 1 +
        9 * coeff univ x.val 2 + 3 * coeff univ x.val 3)) = 0 := by
      unfold cube
      linear_combination -120*a - 18*b - 2*c
    omega
  simp only [q,t,sum_add_distrib,← mul_sum,one,two,three,four,sum_const,
    nsmul_eq_mul,card_univ,n]
  decide

open scoped Classical in
private theorem table17 : ∀ w : Fin 18, 6 ≤ w.val → 2 ∣ w.val →
    0 ≤ quad w.val ∧ (quad w.val = 0 → w.val ≠ 14 ∧ w.val ≠ 16 ∧
      cube w.val = (if w.val = 6 then 192 else 0)) := by
  decide +kernel

open scoped Classical in
theorem even17 (C : Space 17) [Fintype C]
    (he : ∀ x : C, 2 ∣ wt x.val) (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val)
    (hk : 8 ≤ Module.finrank (ZMod 2) C) :
    (∀ x : C, wt x.val ≠ 14 ∧ wt x.val ≠ 16) ∧
    (univ.filter fun x : C => wt x.val = 6).card = 68 := by
  obtain ⟨q,t⟩ := sums C he hd hk
  have row (x : C) (hx : x ≠ 0) := table17 ⟨wt x.val,by
    have : wt x.val ≤ 17 := (card_filter_le _ _).trans (by simp)
    omega⟩ (hd x hx) (he x)
  let lo (x : C) : ℤ := if x = 0 then 11520 else 0
  have bound (x : C) (_ : x ∈ univ) : lo x ≤ quad (wt x.val) := by
    by_cases hx : x = 0
    · subst x
      norm_num [lo,quad,wt]
    simp only [lo,ite_eq_right hx]
    exact (row x hx).1
  have eq : ∑ x : C, lo x = ∑ x : C, quad (wt x.val) := by
    rw [q]
    simp [lo]
  have only (x : C) (hx : x ≠ 0) : wt x.val ≠ 14 ∧ wt x.val ≠ 16 ∧
      cube (wt x.val) = (if wt x.val = 6 then 192 else 0) := by
    have h := (sum_eq_sum_iff_of_le bound).mp eq x (mem_univ x)
    simp only [lo,ite_eq_right hx] at h
    exact (row x hx).2 h.symm
  constructor
  · intro x
    by_cases hx : x = 0
    · subst x
      simp [wt]
    exact ⟨(only x hx).1,(only x hx).2.1⟩
  · have weight (x : C) : cube (wt x.val) = (if x = 0 then 3840 else 0) +
        (if wt x.val = 6 then 192 else 0) := by
      by_cases hx : x = 0
      · subst x
        norm_num [cube,wt]
      rw [ite_eq_right hx,zero_add]
      exact (only x hx).2.2
    simp_rw [weight] at t
    rw [sum_add_distrib,sum_ite_eq',← sum_filter,sum_const,nsmul_eq_mul] at t
    simp only [mem_univ,ite_eq_left] at t
    omega

open scoped Classical in
private theorem lower18 (C : Space 18) [Fintype C] :
    45 * (Fintype.card C : ℤ) ≤ ∑ x : C, quad (wt x.val) := by
  have q (x : C) : quad (wt x.val) = 45 + 15 * coeff univ x.val 2 +
      3 * coeff univ x.val 4 := by
    obtain ⟨_,b,_,d⟩ := expansion C x
    norm_num only [Nat.cast_ofNat] at b d
    have h : 8 * (quad (wt x.val) - (45 + 15 * coeff univ x.val 2 +
        3 * coeff univ x.val 4)) = 0 := by
      unfold quad
      linear_combination -60*b - d
    omega
  simp_rw [q]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
  linarith [positive C 2,positive C 4]

open scoped Classical in
private theorem gap18 (C : Space 18) (he : ∀ x : C, 2 ∣ wt x.val)
    (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 9)
    (x : C) (hx : wt x.val < 18) : wt x.val ≠ 14 ∧ wt x.val ≠ 16 := by
  have ex : ∃ i, x.val i = 0 := by
    by_contra! h
    simp [wt,h] at hx
  obtain ⟨i,hi⟩ := ex
  obtain ⟨R,re,rd,rk,keep⟩ := shorten (m := 17) C he hd {i} {i}
    (by simp) (Subset.refl _) (fun _ h => h)
  have rank : 8 ≤ Module.finrank (ZMod 2) R := by
    rw [hk,card_singleton] at rk
    omega
  let : Fintype R := Fintype.ofFinite R
  obtain ⟨y,hy⟩ := keep x (by simpa using hi)
  rw [← hy]
  exact (even17 R re rd rank).1 y

open scoped Classical in
theorem even18 (C : Space 18) (he : ∀ x : C, 2 ∣ wt x.val)
    (hd : ∀ x : C, x ≠ 0 → 6 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 9) : ∃ x : C, wt x.val = 18 := by
  let : Fintype C := Fintype.ofFinite C
  by_contra! bad
  have n : Fintype.card C = 512 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,hk]
    decide
  have row (x : C) : quad (wt x.val) = if x = 0 then 11520 else 0 := by
    by_cases hx : x = 0
    · subst x
      norm_num [quad,wt]
    rw [ite_eq_right hx]
    have lt : wt x.val < 18 := lt_of_le_of_ne ((card_filter_le _ _).trans (by simp)) (bad x)
    have a := hd x hx
    have b := he x
    have c := gap18 C he hd hk x lt
    rcases (show wt x.val = 6 ∨ wt x.val = 8 ∨ wt x.val = 10 ∨
      wt x.val = 12 by omega) with h | h | h | h <;> rw [h] <;> decide
  have lo := lower18 C
  simp [row,n] at lo

end
end LeanPool.ShortBinaryCodes.General.Base17
