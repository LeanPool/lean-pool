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

public import LeanPool.ShortBinaryCodes.Cubic
import all LeanPool.ShortBinaryCodes.Cubic
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Equality in the square bound through the characters of pairs of positions. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General
open Finset
noncomputable section
variable {n : ℕ}

/-- Distinct increasing pairs of indices give distinct sums of coordinate functionals. -/
def PairSumsDistinct (C : Space n) : Prop :=
  ∀ i j k l : Fin n, i < j → k < l →
    (∀ x : C, x.val i + x.val j = x.val k + x.val l) → i = k ∧ j = l

open scoped Classical in
theorem square_bound (C : Space n) (hn : 2 < n)
    (hw : ∀ x : C, x ≠ 0 →
      (n : ℤ) - 2 * wt x.val = 0 ∨ ((n : ℤ) - 2 * wt x.val) ^ 2 = 2 * n) :
    2 ^ Module.finrank (ZMod 2) C ≤ n^2 ∧
    (2 ^ Module.finrank (ZMod 2) C = n^2 ↔ PairSumsDistinct C) := by
  let : Fintype C := Fintype.ofFinite C
  let N : ℤ := Fintype.card C
  have card : N = 2 ^ Module.finrank (ZMod 2) C := by
    unfold N
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  have hN : 0 < N := by rw [card]; positivity
  let I := Fin n × Fin n
  let s : Finset I := univ.filter fun p => p.1 < p.2
  let v (p : I) := col C p.1 + col C p.2
  let r (x : C) := ∑ p ∈ s, sign (v p x)
  have wave (x : C) : (F C x)^2 = n + 2 * r x := by
    unfold r s
    rw [sum_filter, Fintype.sum_prod_type]
    exact expand C x
  have pairs : 2 * (s.card : ℤ) = (n:ℤ)^2 - n := by
    have hh := wave 0
    rw [F_eq] at hh
    have z : r 0 = (s.card : ℤ) := by simp [r,sign]
    rw [z] at hh
    simp [wt] at hh
    linarith
  -- Away from zero, 2r is either -n or n.
  have row (x : C) : 4 * (r x)^2 =
      (n:ℤ)^2 + (if x = 0 then (n:ℤ)^3 * (n - (2:ℤ)) else 0) := by
    have a := wave x
    rw [F_eq] at a
    by_cases h : x = 0
    · subst x
      have z : r 0 = (s.card : ℤ) := by simp [r,sign]
      rw [ite_eq_left rfl, show 4 * (r 0)^2 = (2 * r 0)^2 by ring, z, pairs]
      ring
    rw [ite_eq_right h, add_zero, show 4 * (r x)^2 = (2 * r x)^2 by ring]
    rcases hw x h with e|e
    · rw [e] at a
      rw [show 2 * r x = -(n:ℤ) by linarith, neg_sq]
    · rw [show 2 * r x = (n:ℤ) by linarith]
  let S := ∑ x : C, (r x)^2
  have score : 4 * S = N * (n:ℤ)^2 + (n:ℤ)^3 * (n - (2:ℤ)) := by
    unfold S
    rw [mul_sum]
    simp_rw [row]
    simp [sum_add_distrib, N]
  -- Orthogonality counts collisions, including the diagonal.
  let diag (p q : I) : ℤ := if p = q then N else 0
  let coll (p q : I) : ℤ := if v p = v q then N else 0
  have energy : S = ∑ p ∈ s, ∑ q ∈ s, coll p q := by
    have expandr (x : C) : (r x)^2 = ∑ p ∈ s, ∑ q ∈ s, sign ((v p + v q) x) := by
      simp only [r, sq, AddMonoidHom.add_apply, sign_add, ← sum_mul, ← mul_sum]
    unfold S
    simp_rw [expandr]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    have eq : (∀ x : C, (v p + v q) x = 0) ↔ v p = v q := by
      simp only [AddMonoidHom.add_apply, (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b)]
      exact ⟨fun h => AddMonoidHom.ext h, fun h x => by rw [h]⟩
    simp only [orthogonal, eq, coll, N]
  have diagval : (∑ p ∈ s, ∑ q ∈ s, diag p q) = s.card * N := by
    have h (p : I) (hp : p ∈ s) : (∑ q ∈ s, diag p q) = N := by
      unfold diag
      rw [sum_ite_eq, ite_eq_left hp]
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  have term (p q : I) : diag p q ≤ coll p q := by
    unfold diag coll
    by_cases e : p = q
    · simp [e]
    · rw [ite_eq_right e]; split <;> omega
  have line (p) (_ : p ∈ s) : (∑ q ∈ s, diag p q) ≤ ∑ q ∈ s, coll p q :=
    sum_le_sum fun q _ => term p q
  have low : (s.card:ℤ) * N ≤ S := by
    rw [← diagval, energy]
    exact sum_le_sum line
  have tight : (s.card:ℤ) * N = S ↔ PairSumsDistinct C := by
    rw [← diagval, energy, sum_eq_sum_iff_of_le line]
    constructor
    · intro h i j k l hij hkl same
      have hp : (i,j) ∈ s := mem_filter.mpr ⟨mem_univ _, hij⟩
      have hq : (k,l) ∈ s := mem_filter.mpr ⟨mem_univ _, hkl⟩
      have eq : v (i,j) = v (k,l) := AddMonoidHom.ext same
      have hit := (sum_eq_sum_iff_of_le (fun q _ => term (i,j) q)).mp (h _ hp) _ hq
      unfold diag coll at hit
      rw [ite_eq_left eq] at hit
      split at hit
      · rename_i e; exact Prod.mk.inj e
      · omega
    · intro h p hp
      refine sum_congr rfl fun q hq => ?_
      have eq : v p = v q ↔ p = q := by
        refine ⟨fun same => ?_, fun e => by rw [e]⟩
        apply Prod.ext
        · exact (h _ _ _ _ (mem_filter.mp hp).2 (mem_filter.mp hq).2
            (fun x => DFunLike.congr_fun same x)).1
        · exact (h _ _ _ _ (mem_filter.mp hp).2 (mem_filter.mp hq).2
            (fun x => DFunLike.congr_fun same x)).2
      simp only [diag, coll, eq]
  have gap : 4 * (S - s.card * N) = (n:ℤ) * (n - (2:ℤ)) * ((n:ℤ)^2 - N) := by
    linear_combination score - 2 * N * pairs
  have pos : 0 < (n:ℤ) * (n - (2:ℤ)) := mul_pos (by omega) (by omega)
  have bd : N ≤ (n:ℤ)^2 := by
    have e := mul_nonneg (show (0:ℤ) ≤ 4 by decide) (sub_nonneg.mpr low)
    rw [gap] at e
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right e pos)
  have eq : N = (n:ℤ)^2 ↔ PairSumsDistinct C := by
    rw [← tight]
    constructor
    · intro h
      have z : (n:ℤ)^2 - N = 0 := by rw [h, sub_self]
      rw [z, mul_zero] at gap
      omega
    · intro h
      rw [← h, sub_self, mul_zero, eq_comm, mul_eq_zero] at gap
      exact (sub_eq_zero.mp (gap.resolve_left pos.ne')).symm
  rw [card] at bd eq
  exact_mod_cast And.intro bd eq

open scoped Classical in
/-- At length 32 the collision test is equivalent to attaining dimension ten. -/
theorem length32_pair_criterion (C : Space 32)
    (hw : ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20) :
    Module.finrank (ZMod 2) C = 10 ↔ PairSumsDistinct C := by
  have e := (square_bound C (by decide) (by
    intro x hx
    rcases hw x hx with h|h|h <;> norm_num [h])).2
  change 2 ^ Module.finrank (ZMod 2) C = (2:ℕ)^10 ↔ _ at e
  rw [(pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective.eq_iff] at e
  exact e

end
end LeanPool.ShortBinaryCodes.General
