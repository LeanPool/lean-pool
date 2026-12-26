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

public import LeanPool.BinaryThreeWeight.Reduction
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The sign of the weight modulo eight and its quadratic derivatives. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight
open Finset

namespace Bias
variable {C : Code} {p : Equiv.Perm Position}

/-- A predicate selecting coordinate positions. -/
abbrev Mask := Position → Prop

open scoped Classical in
/-- Weight of the codeword on positions selected by `P`. -/
noncomputable def wt (P : Mask) (x : C) : ℕ :=
  ∑ i, if P i ∧ x.val i ≠ 0 then 1 else 0

open scoped Classical in
/-- The mask selecting the nonzero coordinates of a codeword. -/
def supp (x : C) : Mask := fun i => x.val i ≠ 0

theorem wt_all (x : C) : wt (fun _ => True) x = weight x.val := by
  simp [wt, weight, hammingNorm, card_filter]

open scoped Classical in
theorem wt_add (P : Mask) (x y : C) :
    wt P (x+y) + 2 * wt (fun i => P i ∧ supp y i) x = wt P x + wt P y := by
  simp only [wt, mul_sum, ← sum_add_distrib, supp]
  apply sum_congr rfl
  intro i _
  change (if P i ∧ x.val i + y.val i ≠ 0 then 1 else 0) + _ = _
  by_cases h : P i
  · simp only [h, true_and]
    exact (by decide : ∀ a b : ZMod 2,
      (if a+b ≠ 0 then 1 else 0) + 2 * (if b ≠ 0 ∧ a ≠ 0 then 1 else 0) =
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0)) _ _
  · simp [h]

theorem twice (x : C) : x+x = 0 := by
  apply Subtype.ext
  funext i
  exact (by decide : ∀ b : ZMod 2, b+b=0) (x.val i)

open scoped Classical in
theorem div4 (hw : AllowedWeights C) (x : C) : 4 ∣ weight x.val := by
  by_cases h : x = 0
  · subst x; simp [weight, hammingNorm]
  have := hw x h
  omega

open scoped Classical in
/-- The sign equal to one precisely when the weight is divisible by eight. -/
def phase (x : C) : ℤ := if weight x.val % 8 = 0 then 1 else -1

/-- Product of the phases of a word and its translate by `d`. -/
def q (d x : C) : ℤ := phase x * phase (x+d)

theorem phase_pm (x : C) : phase x = 1 ∨ phase x = -1 := by
  unfold phase; split <;> simp

theorem q_pm (d x : C) : q d x = 1 ∨ q d x = -1 := by
  unfold q
  rcases phase_pm x with h|h <;> rcases phase_pm (x+d) with k|k <;> simp [h,k]

open scoped Classical in
theorem overlap (hw : AllowedWeights C) (d x : C) :
    2 ∣ wt (supp d) x ∧
    phase d * q d x = if wt (supp d) x % 4 = 0 then 1 else -1 := by
  have a := wt_add (fun _ => True) x d
  simp only [wt_all, true_and] at a
  change weight (x+d).val + 2 * wt (supp d) x = _ at a
  have b := div4 hw x
  have c := div4 hw (x+d)
  have e := div4 hw d
  constructor
  · omega
  unfold q phase
  split_ifs <;> first | rfl | omega

open scoped Classical in
/-- The parity sign of the weight on the common support of `d` and `u`. -/
noncomputable def polar (d u x : C) : ℤ :=
  if wt (fun i => supp d i ∧ supp u i) x % 2 = 0 then 1 else -1

open scoped Classical in
theorem polar_add (d u x y : C) : polar d u (x+y) = polar d u x * polar d u y := by
  have := wt_add (fun i => supp d i ∧ supp u i) x y
  unfold polar
  split_ifs <;> first | rfl | omega

open scoped Classical in
theorem quadratic_aux (hw : AllowedWeights C) (d u x : C) :
    phase d * q d (x+u) = (phase d * q d x) * (phase d * q d u) * polar d u x := by
  have a := wt_add (supp d) x u
  obtain ⟨b, bx⟩ := overlap hw d x
  obtain ⟨c, cu⟩ := overlap hw d u
  rw [(overlap hw d (x+u)).2, bx, cu]
  unfold polar
  split_ifs <;> first | rfl | omega

theorem quadratic (hw : AllowedWeights C) (d : C) (hd : phase d = 1) (u x : C) :
    q d (x+u) = q d x * q d u * polar d u x := by
  simpa only [hd, one_mul] using quadratic_aux hw d u x

theorem difference (hw : AllowedWeights C) (d u x : C) :
    q d x * q d (x+u) = phase d * q d u * polar d u x := by
  have t := quadratic_aux hw d u x
  rcases phase_pm d with h|h <;> rcases q_pm d x with k|k <;>
    rw [h, k] at t ⊢ <;> simp only [one_mul, neg_neg, neg_mul, mul_neg] at t ⊢ <;> omega

open scoped Classical in
theorem char_sum {A : Type*} [AddCommGroup A] [Fintype A] (f : A → ℤ)
    (pm : ∀ x, f x = 1 ∨ f x = -1) (mul : ∀ x y, f (x + y) = f x * f y) :
    ∑ x, f x = (Fintype.card A : ℤ) ∨ ∑ x, f x = 0 := by
  by_cases h : ∀ x, f x = 1
  · left; simp [h]
  obtain ⟨u, hu⟩ := Classical.not_forall.mp h
  have eq := Equiv.sum_comp (Equiv.addRight u) f
  change ∑ x, f (x+u) = ∑ x, f x at eq
  simp only [mul, (pm u).resolve_left hu, mul_neg_one, sum_neg_distrib] at eq
  right; omega

open scoped Classical in
theorem polar_sum [Fintype C] (d u : C) :
    ∑ x, polar d u x = (Fintype.card C : ℤ) ∨ ∑ x, polar d u x = 0 :=
  char_sum _ (fun x => by unfold polar; split <;> simp) (polar_add d u)

open scoped Classical in
/-- Second moment, allowing repeated coordinate functionals. -/
theorem total_phase [Fintype C] (hw : AllowedWeights C) (hc : Fintype.card C = 512) :
    ∃ t : ℤ, 0 ≤ t ∧ ∑ x : C, phase x = -184 - 32*t := by
  let hit (i j : Position) : Prop := ∀ x : C, x.val i = x.val j
  let f (i j : Position) : ℤ := if i < j ∧ hit i j then 1 else 0
  have count (i j : Position) :
      ∑ x : C, sign (x.val i) * sign (x.val j) =
        512 * ((if i = j then 1 else 0) + f i j + f j i) := by
    have char := orthogonal (ev C i + ev C j)
    change (∑ x : C, sign (x.val i + x.val j)) =
      if ∀ x : C, x.val i + x.val j = 0 then (Fintype.card C : ℤ) else 0 at char
    have zero : ∀ a b : ZMod 2, a+b=0 ↔ a=b := by decide
    simp only [sign_add, zero, hc] at char
    rw [char]
    have symm : hit j i ↔ hit i j := forall_congr' fun _ => eq_comm
    change (if hit i j then _ else _) = _
    rcases lt_trichotomy i j with h|h|h
    · by_cases e : hit i j <;> norm_num [f, symm, e, h, h.ne, not_lt.mpr h.le]
    · subst j; norm_num [f, hit]
    · by_cases e : hit i j <;> norm_num [f, symm, e, h, h.ne', not_lt.mpr h.le]
  have row (x : C) : (signedWeight x.val)^2 =
      32 - 32 * phase x + if x = 0 then 2304 else 0 := by
    by_cases h : x = 0
    · subst x; norm_num [signed_eq, phase, weight]
    rcases hw x h with w|w|w <;> norm_num [h, signed_eq, phase, w]
  have expand (x : C) : (signedWeight x.val)^2 =
      ∑ i, ∑ j, sign (x.val i) * sign (x.val j) := by
    simp only [← mul_sum, ← sum_mul, signedWeight, sq]
  have total : (∑ x : C, (signedWeight x.val)^2) =
      ∑ i, ∑ j, 512 * ((if i = j then 1 else 0) + f i j + f j i) := by
    simp_rw [expand, ← count]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  refine ⟨∑ i, ∑ j, f i j, sum_nonneg (fun _ _ => sum_nonneg fun _ _ => ?_), ?_⟩
  · unfold f; split <;> decide
  have rev : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  simp [row, sum_add_distrib, sum_sub_distrib, ← mul_sum, hc, rev] at total
  omega

end Bias
end LeanPool.BinaryThreeWeight
