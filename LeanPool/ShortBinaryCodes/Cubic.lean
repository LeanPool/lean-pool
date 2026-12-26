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

public import LeanPool.ShortBinaryCodes.Universal
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A cubic divisibility condition for codes with restricted signed weights. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General
open Finset
noncomputable section
variable {n : ℕ} (C : Space n)

open scoped Classical in
private theorem expand (x : C) :
    (F C x)^2 = n + 2 * ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then sign ((col C i + col C j) x) else 0) := by
  let f (i j : Fin n) := if i < j then sign (x.val i)*sign (x.val j) else (0:ℤ)
  have part (i j : Fin n) : sign (x.val i)*sign (x.val j) =
      (if i = j then 1 else 0) + f i j + f j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,h.ne,not_lt.mpr h.le]
    · subst j; simp [f,sign]; split <;> norm_num
    · simp [f,h,h.ne',not_lt.mpr h.le,mul_comm]
  have rev : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [F,sq,sum_mul]
  conv_lhs => simp only [mul_sum,part,sum_add_distrib,rev]
  simp [f,AddMonoidHom.add_apply,sign_add,col]
  ring

open scoped Classical in
theorem cubic_divisibility (b : ℤ) (even : Even (n : ℤ))
    (hw : ∀ x : C, x ≠ 0 → (n:ℤ)-2 * (wt x.val : ℤ) = 0 ∨ ((n:ℤ)-2 * (wt x.val : ℤ)) ^ 2 = 2 * b) :
    (2:ℤ) * 2^Module.finrank (ZMod 2) C ∣ (n:ℤ)^3 - 2*b*n := by
  let : Fintype C := Fintype.ofFinite C
  let N : ℤ := Fintype.card C
  have div (l : C →+ ZMod 2) : N ∣ ∑ x, sign (l x) := by
    rw [orthogonal]
    split
    · exact dvd_refl _
    · exact dvd_zero _
  have one : N ∣ ∑ x : C, F C x := by
    unfold F
    rw [sum_comm]
    exact dvd_sum (fun i _ => div (col C i))
  let g (x : C) := ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then sign ((col C i + col C j) x) else 0)
  have three : N ∣ ∑ x : C, g x * F C x := by
    unfold g
    simp only [sum_mul]
    rw [sum_comm]
    apply dvd_sum
    intro i _
    rw [sum_comm]
    apply dvd_sum
    intro j _
    by_cases h : i < j
    · simp only [h,ite_true,F,mul_sum]
      rw [sum_comm]
      apply dvd_sum
      intro k _
      have dk := div (col C i + col C j + col C k)
      simp only [AddMonoidHom.add_apply,sign_add] at dk ⊢
      exact dk
    · simp [h]
  have row (x : C) : (n-2*b)*F C x + 2*(g x*F C x) =
      if x = 0 then (n:ℤ)^3 - 2*b*n else 0 := by
    have e : (F C x)^2 = n + 2*g x := expand C x
    calc
      _ = ((F C x)^2 - 2*b)*F C x := by rw [e]; ring
      _ = _ := by
        rw [F_eq]
        by_cases h : x = 0
        · subst x; simp [wt]; ring
        rw [ite_eq_right h]
        rcases hw x h with a|a <;> simp [a]
  have total := sum_congr (s₁ := univ) rfl (fun x _ => row x)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at total
  simp only [sum_ite_eq',mem_univ,ite_true] at total
  obtain ⟨q,hq⟩ := one
  obtain ⟨r,hr⟩ := three
  obtain ⟨m,hm⟩ := even
  have card : N = (2:ℤ)^Module.finrank (ZMod 2) C := by
    unfold N
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    simp
  rw [← card,← total,hq,hr,hm]
  exact ⟨(m-b)*q+r, by ring⟩

open scoped Classical in
theorem length96 (C : Space 96)
    (hw : ∀ x : C, x ≠ 0 → wt x.val = 40 ∨ wt x.val = 48 ∨ wt x.val = 56) :
    Module.finrank (ZMod 2) C ≤ 12 := by
  have h := cubic_divisibility C 128 (by exact ⟨48, by norm_num⟩) (by
    intro x hx
    rcases hw x hx with e|e|e <;> norm_num [e])
  by_contra! high
  have div : (2:ℤ) * 2^13 ∣ 2 * 2^Module.finrank (ZMod 2) C :=
    mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  have bad := div.trans h
  norm_num at bad
end
end LeanPool.ShortBinaryCodes.General
