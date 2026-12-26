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

public import LeanPool.Distance42.FourBound
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A dimension lower bound from the first weight moment

For a binary linear code of length 42 with minimum distance at least 20,
one word of weight at least 32 forces the number of weight-28 words to
be strictly smaller than the dimension. Zero and repeated columns are allowed.
-/

@[expose] public section
namespace Residual42
open Finset FlatMoments

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))

open scoped Classical in
/-- In each column at most half of the messages have a one. -/
private theorem column_bound (a : V →ₗ[ZMod 2] ZMod 2) :
    2 * (univ.filter fun v => a v ≠ 0).card ≤ Fintype.card V := by
  by_cases h : ∃ u, a u ≠ 0
  · obtain ⟨u,hu⟩ := h
    let bit (v : V) : ℕ := if a v ≠ 0 then 1 else 0
    have flip (v : V) : bit v + bit (v+u) = 1 := by
      simp only [bit,map_add]
      exact (by decide : ∀ x b : ZMod 2, b ≠ 0 →
        (if x ≠ 0 then 1 else 0 : ℕ) + (if x+b ≠ 0 then 1 else 0) = 1) _ _ hu
    have total := sum_congr (s₁ := univ) rfl (fun v _ => flip v)
    have shift : ∑ x, bit (x+u) = ∑ x, bit x := Equiv.sum_comp (Equiv.addRight u) bit
    rw [sum_add_distrib, shift] at total
    simpa only [bit, ← card_filter, ← two_mul, sum_const, card_univ, smul_eq_mul,
      mul_one] using total.le
  push Not at h
  simp [h]

open scoped Classical in
/-- The excess over weight 20 at the high word and the weight-28 words
fits within the first moment bound of 21 times the number of messages. -/
private theorem excess_bound (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (hu : 32 ≤ weight i u) : 8 * count i 28 ≤ Fintype.card V + 8 := by
  have hz : weight i 0 = 0 := by simp [weight]
  have row (x : V) :
      20 + (if weight i x = 28 then 8 else 0) + (if x = u then 12 else 0) ≤
      weight i x + (if x = 0 then 20 else 0) := by
    by_cases hx : x = 0
    · have ne : 0 ≠ u := by intro h; subst u; omega
      simp [hx,hz,ne]
    have := hw x hx
    split_ifs <;> subst_vars <;> omega
  have lo := sum_le_sum (s := univ) (fun x _ => row x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_ite_eq',
    mem_univ, ite_true, sum_ite] at lo
  have hi := sum_le_sum (s := univ) (fun j _ => column_bound (i j))
  simp only [card_filter, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hi
  rw [sum_comm] at hi
  simp only [← card_filter] at hi
  change 2 * ∑ x, weight i x ≤ 42 * Fintype.card V at hi
  unfold count
  omega

open scoped Classical in
/-- With a word of weight at least 32 present, the dimension is at least
one more than the number of words of weight 28. This includes count zero. -/
theorem heavy_lower (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (hu : 32 ≤ weight i u) :
    count i 28 + 1 ≤ Module.finrank (ZMod 2) V := by
  have hz : weight i 0 = 0 := by simp [weight]
  have ne : u ≠ 0 := by intro h; subst u; omega
  -- Counting zero and u separately gives the bound for counts zero and one.
  let B := univ.filter fun x => weight i x = 28
  have h0 : (0 : V) ∉ B := by simp [B,hz]
  have h1 : u ∉ insert 0 B := by simp [B,ne]; omega
  have n := card_le_univ (insert u (insert 0 B))
  rw [card_insert_of_notMem h1, card_insert_of_notMem h0] at n
  change count i 28 + 1 + 1 ≤ Fintype.card V at n
  -- For counts 2, 3 and 4 the first moment gives at least 8, 16 and 24 messages.
  have ex := excess_bound i hw u hu
  have four := FlatGap.high_weight_four i hw u hu
  by_contra! bad
  have p := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show Module.finrank (ZMod 2) V ≤ count i 28 by omega)
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at n ex
  rcases (show count i 28 = 0 ∨ count i 28 = 1 ∨ count i 28 = 2 ∨
    count i 28 = 3 ∨ count i 28 = 4 by omega) with h|h|h|h|h <;>
    rw [h] at p <;> omega

end Residual42
