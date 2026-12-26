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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.NormNum

/-! Counting equal columns and heavy messages of a binary code on 64 messages. -/

@[expose] public section
namespace FlatMoments
open Finset
noncomputable section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

open scoped Classical in
/-- Number of nonzero entries after evaluating the 42 coordinate forms. -/
def weight (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (v : V) : ℕ :=
  (univ.filter fun j => i j v ≠ 0).card

open scoped Classical in
/-- Ordered pairs of distinct coordinates with the same linear form. -/
def ordered (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) : ℕ :=
  (univ.filter fun p : Fin 42 × Fin 42 => p.1 ≠ p.2 ∧ i p.1 = i p.2).card

open scoped Classical in
/-- Number of positions carrying the specified linear form. -/
def multiplicity (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (a : V →ₗ[ZMod 2] ZMod 2) : ℕ :=
  (univ.filter fun j => i j = a).card

variable [Fintype V]

open scoped Classical in
/-- Number of messages encoding a word of the specified weight. -/
def count (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (n : ℕ) : ℕ :=
  (univ.filter fun v => weight i v = n).card

open scoped Classical in
/-- Count the messages of the given weight in the kernel of one form. -/
def partialCount (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (a : V →ₗ[ZMod 2] ZMod 2) (n : ℕ) : ℕ :=
  (univ.filter fun v => weight i v = n ∧ a v = 0).card

open scoped Classical in
/-- Count the messages of the given weight in both kernels. -/
def jointCount (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (a b : V →ₗ[ZMod 2] ZMod 2) (n : ℕ) : ℕ :=
  (univ.filter fun v => weight i v = n ∧ a v = 0 ∧ b v = 0).card

open scoped Classical in
/-- Integer sign of a binary symbol. -/
private def sgn (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

private theorem sgn_add : ∀ u v : ZMod 2, sgn (u + v) = sgn u * sgn v := by decide

open scoped Classical in
private theorem orthogonal (a : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) :
    ∑ v, sgn (a v) = 0 := by
  obtain ⟨u,hu⟩ := Classical.not_forall.mp (show ¬∀ v, a v = 0 from
    fun h => ha (LinearMap.ext h))
  have eq := Equiv.sum_comp (Equiv.addRight u) (fun v => sgn (a v))
  have neg (v : V) : sgn (a (v + u)) = -sgn (a v) := by
    rw [map_add, sgn_add, show sgn (a u) = -1 by simp [sgn, hu], mul_neg_one]
  change (∑ v, sgn (a (v + u))) = ∑ v, sgn (a v) at eq
  simp only [neg, sum_neg_distrib] at eq
  omega

omit [Fintype V] in
private theorem sum_zero_iff (a b : V →ₗ[ZMod 2] ZMod 2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    exact (by decide : ∀ p q : ZMod 2, p + q = 0 → p = q) _ _ (DFunLike.congr_fun h x)
  · rintro rfl
    apply LinearMap.ext
    intro x
    exact (by decide : ∀ p : ZMod 2, p + p = 0) _

open scoped Classical in
private theorem cross (hv : Fintype.card V = 64) (a b : V →ₗ[ZMod 2] ZMod 2) :
    (∑ v, sgn (a v) * sgn (b v)) = if a = b then (64 : ℤ) else 0 := by
  by_cases h : a = b
  · have one (v : V) : sgn (b v) * sgn (b v) = 1 := by unfold sgn; split <;> norm_num
    simp [h, one, hv]
  · rw [ite_eq_right h]
    simpa only [LinearMap.add_apply, sgn_add] using orthogonal (a+b) (mt (sum_zero_iff a b).mp h)

variable (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))

open scoped Classical in
/-- Sum of the coordinate signs for a given message. -/
private def signed (v : V) : ℤ := ∑ j, sgn (i j v)

open scoped Classical in
omit [Fintype V] in
private theorem signed_eq (v : V) : signed i v = 42 - 2 * (weight i v : ℤ) := by
  have bit (j : Fin 42) : sgn (i j v) = 1 - (if i j v ≠ 0 then 2 else 0 : ℤ) := by
    by_cases h : i j v = 0 <;> simp [sgn,h]
  simp only [signed, bit, sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin, weight]
  omega

open scoped Classical in
private theorem first (hn : ∀ j, i j ≠ 0) : ∑ v, signed i v = 0 := by
  unfold signed
  rw [sum_comm]
  exact sum_eq_zero fun j _ => orthogonal _ (hn j)

open scoped Classical in
private theorem second (hv : Fintype.card V = 64) :
    ∑ v, signed i v ^ 2 = 64 * (42 + (ordered i : ℤ)) := by
  have row (v : V) : signed i v ^ 2 = ∑ p : Fin 42 × Fin 42,
      sgn (i p.1 v) * sgn (i p.2 v) := by
    rw [Fintype.sum_prod_type, signed, sq, sum_mul]
    simp only [mul_sum]
  have pair (p : Fin 42 × Fin 42) :
      (∑ v, sgn (i p.1 v) * sgn (i p.2 v)) =
        (if p.1 = p.2 then 64 else 0 : ℤ) +
        (if p.1 ≠ p.2 ∧ i p.1 = i p.2 then 64 else 0 : ℤ) := by
    rw [cross hv]
    by_cases h : p.1 = p.2 <;> simp [h]
  have diag : (∑ p : Fin 42 × Fin 42, if p.1 = p.2 then (64 : ℤ) else 0) = 42 * 64 := by
    rw [Fintype.sum_prod_type]
    simp
  simp_rw [row]
  rw [sum_comm]
  simp_rw [pair]
  rw [sum_add_distrib, diag]
  simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, ordered]
  omega

open scoped Classical in
omit [Module (ZMod 2) V] in
private theorem one_zero : (univ.filter fun v : V => v = 0).card = 1 := by
  rw [show (univ.filter fun v : V => v = 0) = {0} by ext v; simp, card_singleton]

open scoped Classical in
private theorem spectral_totals (hv : Fintype.card V = 64)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28) :
    (∑ v, signed i v) = 168 - 8 * (count i 24 : ℤ) - 16 * (count i 28 : ℤ) ∧
    (∑ v, signed i v ^ 2) = 2016 + 32 * (count i 24 : ℤ) + 192 * (count i 28 : ℤ) := by
  have row (v : V) :
      signed i v = 2 + (if v = 0 then 40 else 0 : ℤ) -
        (if weight i v = 24 then 8 else 0 : ℤ) - (if weight i v = 28 then 16 else 0 : ℤ) ∧
      signed i v ^ 2 = 4 + (if v = 0 then 1760 else 0 : ℤ) +
        (if weight i v = 24 then 32 else 0 : ℤ) + (if weight i v = 28 then 192 else 0 : ℤ) := by
    rw [signed_eq]
    by_cases h : v = 0
    · subst v
      norm_num [weight]
    rcases hw v h with t|t|t <;> norm_num [h,t]
  constructor
  · simp_rw [fun v => (row v).1]
    simp only [sum_sub_distrib, sum_add_distrib, sum_ite, sum_const_zero, add_zero,
      sum_const, nsmul_eq_mul, card_univ, hv, count, one_zero]
    omega
  · simp_rw [fun v => (row v).2]
    simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      card_univ, hv, count, one_zero]
    omega

open scoped Classical in
/-- Ordered collisions count each pair twice. -/
theorem moments (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28) :
    ordered i = 2 * count i 28 ∧ count i 24 + 2 * count i 28 = 21 := by
  obtain ⟨h₁,h₂⟩ := spectral_totals i hv hw
  rw [first i hn] at h₁
  rw [second i hv] at h₂
  omega

open scoped Classical in
private theorem transform (hv : Fintype.card V = 64) (a : V →ₗ[ZMod 2] ZMod 2) :
    (∑ v, signed i v * sgn (a v)) = 64 * (multiplicity i a : ℤ) := by
  simp only [signed, sum_mul]
  rw [sum_comm]
  simp_rw [cross hv]
  simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, multiplicity]
  omega

open scoped Classical in
/-- Weighted messages on the kernel of any nonzero column label. -/
theorem partial_sum (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)
    (a : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) :
    partialCount i a 24 + 2 * partialCount i a 28 + 4 * multiplicity i a = 13 := by
  have row (v : V) :
      signed i v + signed i v * sgn (a v) =
        2 + 2 * sgn (a v) + (if v = 0 then 80 else 0 : ℤ) -
        (if weight i v = 24 ∧ a v = 0 then 16 else 0 : ℤ) -
        (if weight i v = 28 ∧ a v = 0 then 32 else 0 : ℤ) := by
    rw [signed_eq]
    by_cases h : v = 0
    · subst v
      norm_num [weight,sgn]
    rcases hw v h with t|t|t <;> by_cases z : a v = 0 <;> norm_num [h,t,z,sgn]
  have h := sum_congr (s₁ := univ) rfl (fun v _ => row v)
  simp only [sum_sub_distrib, sum_add_distrib, first i hn, transform i hv, ← mul_sum,
    orthogonal a ha, sum_ite, sum_const_zero, add_zero,
    sum_const, nsmul_eq_mul, card_univ, hv, one_zero] at h
  unfold partialCount
  omega

open scoped Classical in
private theorem pair_sum (a b : V →ₗ[ZMod 2] ZMod 2) (n : ℕ) :
    partialCount i a n + partialCount i b n + partialCount i (a+b) n =
      count i n + 2 * jointCount i a b n := by
  have row (v : V) :
      (if weight i v = n ∧ a v = 0 then 1 else 0 : ℕ) +
      (if weight i v = n ∧ b v = 0 then 1 else 0 : ℕ) +
      (if weight i v = n ∧ (a+b) v = 0 then 1 else 0 : ℕ) =
      (if weight i v = n then 1 else 0 : ℕ) +
      (if weight i v = n ∧ a v = 0 ∧ b v = 0 then 2 else 0 : ℕ) := by
    by_cases t : weight i v = n
    · simp only [t, true_and, ite_true, LinearMap.add_apply]
      exact (by decide : ∀ x y : ZMod 2, (if x = 0 then 1 else 0 : ℕ) +
        (if y = 0 then 1 else 0 : ℕ) + (if x+y = 0 then 1 else 0 : ℕ) =
        1 + (if x = 0 ∧ y = 0 then 2 else 0 : ℕ)) (a v) (b v)
    · simp [t]
  have h := sum_congr (s₁ := univ) rfl (fun v _ => row v)
  simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul,
    mul_one] at h
  unfold partialCount count jointCount
  omega

open scoped Classical in
/-- Weighted messages on the common kernel of two distinct nonzero labels. -/
theorem joint_sum (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)
    (a b : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    jointCount i a b 24 + 2 * jointCount i a b 28 +
      2 * (multiplicity i a + multiplicity i b + multiplicity i (a+b)) = 9 := by
  have h₁ := partial_sum i hv hn hw a ha
  have h₂ := partial_sum i hv hn hw b hb
  have h₃ := partial_sum i hv hn hw (a+b) (mt (sum_zero_iff a b).mp hab)
  have h₄ := (moments i hv hn hw).2
  have h₅ := pair_sum i a b 24
  have h₆ := pair_sum i a b 28
  omega

open scoped Classical in
omit [Fintype V] in
theorem multiplicity_zero (hn : ∀ j, i j ≠ 0) :
    multiplicity i 0 = 0 := by simp [multiplicity, hn]

open scoped Classical in
/-- A kernel cannot contain exactly one message of weight 24. A column
detecting that message would give a common kernel with an even count. -/
theorem partial_lower (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)
    (a : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) :
    3 ≤ partialCount i a 24 := by
  have hs := partial_sum i hv hn hw a ha
  suffices partialCount i a 24 ≠ 1 by omega
  intro h
  unfold partialCount at h
  obtain ⟨v,hv'⟩ := card_eq_one.mp h
  have mem : v ∈ univ.filter (fun x => weight i x = 24 ∧ a x = 0) := by
    rw [hv']
    exact mem_singleton_self _
  obtain ⟨hwv,hav⟩ := (mem_filter.mp mem).2
  obtain ⟨j,hj⟩ := Classical.not_forall.mp
    (show ¬∀ j, i j v = 0 by intro he; simp [weight,he] at hwv)
  have ne : a ≠ i j := by
    intro he
    exact hj (he ▸ hav)
  have eq : jointCount i a (i j) 24 = 0 := by
    unfold jointCount
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨wx,ax,jx⟩ := (mem_filter.mp hx).2
    have mx : x ∈ univ.filter (fun w => weight i w = 24 ∧ a w = 0) :=
      mem_filter.mpr ⟨mem_univ _,wx,ax⟩
    rw [hv', mem_singleton] at mx
    exact hj (mx ▸ jx)
  have t := joint_sum i hv hn hw a (i j) ha (hn j) ne
  omega

open scoped Classical in
/-- No column label occurs more than twice. -/
theorem multiplicity_le_two (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)
    (a : V →ₗ[ZMod 2] ZMod 2) : multiplicity i a ≤ 2 := by
  by_cases ha : a = 0
  · rw [ha, multiplicity_zero i hn]
    decide
  have hs := partial_sum i hv hn hw a ha
  have hl := partial_lower i hv hn hw a ha
  omega

open scoped Classical in
/-- The two possible types of a shortening at a double column. -/
theorem incidence (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)
    (a : V →ₗ[ZMod 2] ZMod 2) (ha : multiplicity i a = 2) :
    (partialCount i a 24 = 5 ∧ partialCount i a 28 = 0) ∨
    (partialCount i a 24 = 3 ∧ partialCount i a 28 = 1) := by
  have hz : a ≠ 0 := by intro h; rw [h, multiplicity_zero i hn] at ha; contradiction
  have hs := partial_sum i hv hn hw a hz
  have hl := partial_lower i hv hn hw a hz
  omega

open scoped Classical in
/-- A pair of distinct double columns kills precisely one weight-24 message,
kills no weight-28 message, and has a missing sum. -/
theorem joint (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28)
    (a b : V →ₗ[ZMod 2] ZMod 2) (ha : multiplicity i a = 2)
    (hb : multiplicity i b = 2) (hab : a ≠ b) :
    jointCount i a b 24 = 1 ∧ jointCount i a b 28 = 0 ∧ multiplicity i (a+b) = 0 := by
  have za : a ≠ 0 := by intro h; rw [h, multiplicity_zero i hn] at ha; contradiction
  have zb : b ≠ 0 := by intro h; rw [h, multiplicity_zero i hn] at hb; contradiction
  have hs := joint_sum i hv hn hw a b za zb hab
  omega

open scoped Classical in
omit [Fintype V] in
private theorem mass_by_positions :
    (∑ j, multiplicity i (i j)) = ordered i + 42 := by
  have slice (j k : Fin 42) : (if i k = i j then 1 else 0 : ℕ) =
      (if j ≠ k ∧ i j = i k then 1 else 0 : ℕ) + (if j = k then 1 else 0 : ℕ) := by
    by_cases h : j = k
    · simp [h]
    · simp [h, eq_comm (a := i k) (b := i j)]
  have pos (j : Fin 42) :
      multiplicity i (i j) = ∑ k, (if i k = i j then 1 else 0 : ℕ) := by
    simp [multiplicity]
  have prod : ordered i = ∑ p : Fin 42 × Fin 42,
      (if p.1 ≠ p.2 ∧ i p.1 = i p.2 then 1 else 0 : ℕ) := by
    simp [ordered]
  rw [prod, Fintype.sum_prod_type]
  simp_rw [pos, slice]
  simp [sum_add_distrib]

variable [Fintype (V →ₗ[ZMod 2] ZMod 2)]

open scoped Classical in
omit [Fintype V] in
private theorem mass_by_labels (f : ℕ → ℕ) :
    (∑ j, f (multiplicity i (i j))) = ∑ a, multiplicity i a * f (multiplicity i a) := by
  have pos (j : Fin 42) : f (multiplicity i (i j)) =
      ∑ a, if i j = a then f (multiplicity i a) else 0 := by simp
  simp_rw [pos]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [sum_ite, multiplicity]

open scoped Classical in
/-- The number of double column labels is the number of weight-28 messages. -/
theorem double_count (hv : Fintype.card V = 64) (hn : ∀ j, i j ≠ 0)
    (hw : ∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28) :
    (univ.filter fun a => multiplicity i a = 2).card = count i 28 := by
  have split (a : V →ₗ[ZMod 2] ZMod 2) :
      multiplicity i a * multiplicity i a =
        multiplicity i a + (if multiplicity i a = 2 then 2 else 0) := by
    have h := multiplicity_le_two i hv hn hw a
    have side : multiplicity i a = 0 ∨ multiplicity i a = 1 ∨ multiplicity i a = 2 := by omega
    rcases side with e|e|e <;> simp [e]
  have total := mass_by_labels i (fun _ => 1)
  simp at total
  have pair := mass_by_labels i (fun n => n)
  rw [mass_by_positions] at pair
  simp_rw [split] at pair
  simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at pair
  have h := (moments i hv hn hw).1
  omega

end
end FlatMoments
