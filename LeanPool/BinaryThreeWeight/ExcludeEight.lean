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

public import LeanPool.BinaryThreeWeight.Fixed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Excluding a fixed subcode with eight words by Walsh sums. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Bias
open Finset

variable {C : Code} {p : Equiv.Perm Position}
local notation "D" => fixedSubcode C p

open scoped Classical in
/-- The number of codewords where the difference in direction `d` is negative. -/
noncomputable def size [Fintype C] (d : C) : ℤ :=
  (univ.filter fun x : C => q d x = -1).card

open scoped Classical in
theorem walsh [Fintype C] (d : C) :
    ∑ x, q d x = (Fintype.card C : ℤ) - 2 * size d := by
  have r (x : C) : q d x = 1 - (if q d x = -1 then 2 else 0) := by
    rcases q_pm d x with h|h <;> simp [h]
  conv_lhs => arg 2; ext x; rw [r x]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    sum_ite, size]
  ring

namespace Action
variable [Fintype C] [Fintype (fixedSubcode C p)] (a : Action C p)
include a

open scoped Classical in
/-- Summing the autocorrelation by differences uses the constant value
on each fixed coset twice, first inside the square and then outside. -/
theorem square (hc : Fintype.card C = 512) (hd : Fintype.card D = 8) (d : D) :
    (4096 : ℤ) ∣ (∑ x, q d.val x)^2 := by
  let h (u : C) := ∑ x, q d.val x * q d.val (x+u)
  have e : (∑ x, q d.val x)^2 = ∑ u, h u := by
    have shift (x : C) : ∑ u, q d.val (x+u) = ∑ u, q d.val u :=
      Equiv.sum_comp (Equiv.addLeft x) (q d.val)
    unfold h
    rw [sum_comm, sq]
    simp only [← mul_sum, shift, ← sum_mul]
  have m (u : C) : 512 ∣ h u := by
    have pt (x : C) : q d.val x * q d.val (x+u) = q d.val u * polar d.val u x := by
      rw [quadratic a.hw _ (a.fixed_phase _ d.property)]
      rcases q_pm d.val x with r|r <;> rw [r] <;> ring
    simp only [h, pt, ← mul_sum]
    rcases polar_sum d.val u with r|r
    · rw [r, hc]
      exact dvd_mul_left _ _
    rw [r, mul_zero]; exact dvd_zero _
  have inv (u : C) (v : D) : h (u+v.val) = h u := by simp only [h, ← add_assoc, a.invariant]
  have s := a.inv_sum (fun u => h u / 512) (fun u v => by rw [inv])
  rw [hd] at s
  have h' (u : C) : h u = 512 * (h u / 512) := (Int.mul_ediv_cancel' (m u)).symm
  rw [e]
  conv_rhs => arg 2; ext u; rw [h' u]
  rw [← mul_sum]
  exact mul_dvd_mul (dvd_refl (512:ℤ)) s

omit [Fintype (fixedSubcode C p)] in
open scoped Classical in
theorem lower (hc : Fintype.card C = 512) (d : D) (pos : size d.val ≠ 0) :
    128 ≤ size d.val := by
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (univ.filter fun x : C => q d.val x = -1).card by
    unfold size at pos; omega)
  have neg := (mem_filter.mp hu).2
  have step (x : C) : q d.val x + q d.val (x+u) ≤ 1 - polar d.val u x := by
    rw [quadratic a.hw _ (a.fixed_phase _ d.property), neg]
    rcases q_pm d.val x with h|h <;> rw [h] <;> unfold polar <;> split <;> decide
  have b := sum_le_sum (s := univ) fun x _ => step x
  have shift : ∑ x, q d.val (x+u) = ∑ x, q d.val x :=
    Equiv.sum_comp (Equiv.addRight u) _
  rw [sum_add_distrib, sum_sub_distrib, shift, walsh, sum_const,
    card_univ, nsmul_eq_mul, mul_one, hc] at b
  rcases polar_sum d.val u with h|h <;> omega

open scoped Classical in
theorem counts (hc : Fintype.card C = 512) (hd : Fintype.card D = 8) (d : D) :
    (32 : ℤ) ∣ size d.val ∧ (size d.val = 0 ∨ 192 ≤ size d.val) := by
  have b := a.square hc hd d
  rw [walsh, hc] at b
  have t : (3:ℤ) ∣ size d.val := Int.natCast_dvd_natCast.mpr (a.triples d)
  by_cases h : size d.val = 0
  · simp [h]
  have lo := a.lower hc d h
  have hi : size d.val ≤ 512 := by
    have h' := card_filter_le (s := univ) (fun x : C => q d.val x = -1)
    rw [card_univ, hc] at h'
    unfold size; omega
  have test : ∀ i : Fin 513, (3:ℤ) ∣ i.val → 128 ≤ (i.val:ℤ) →
      (4096 : ℤ) ∣ (512 - 2 * (i.val:ℤ))^2 → (32 : ℤ) ∣ i.val ∧ 192 ≤ (i.val:ℤ) := by
    decide +kernel
  have e : ((size d.val).toNat : ℤ) = size d.val := by omega
  have r := test ⟨(size d.val).toNat, by omega⟩
  simp only [e] at r
  exact ⟨(r t lo b).1, .inr (r t lo b).2⟩

open scoped Classical in
theorem total_size (hc : Fintype.card C = 512) (hd : Fintype.card D = 8) :
    ∃ t : ℤ, 0 ≤ t ∧ ∑ d : D, size d.val = 1248 - 128*t := by
  obtain ⟨t, ht, eq⟩ := total_phase a.hw hc
  refine ⟨t, ht, ?_⟩
  have h := sum_congr (s₁ := (univ : Finset C)) rfl fun x _ => a.phase_coset hd x
  have c : (univ.filter fun x : C => x ∈ D).card = 8 :=
    (Fintype.card_subtype _).symm.trans hd
  have s (d : D) : ∑ x : C, phase (x+d.val) = ∑ x : C, phase x :=
    Equiv.sum_comp (Equiv.addRight d.val) _
  rw [sum_comm, sum_sub_distrib, sum_comm (f := fun x (d : D) => q d.val x)] at h
  simp only [s, eq, walsh, sum_sub_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero,
    sum_const, nsmul_eq_mul, card_univ, hc, hd, c] at h
  omega

open scoped Classical in
theorem exclude (hc : Fintype.card C = 512) (hd : Fintype.card D = 8) : False := by
  obtain ⟨t, ht, total⟩ := a.total_size hc hd
  by_cases h : ∃ u : D, u ≠ 0 ∧ size u.val = 0
  · obtain ⟨u, hu, zero⟩ := h
    have pos (x : C) : q u.val x = 1 := by
      rcases q_pm u.val x with k|k
      · exact k
      have b := card_pos.mpr (show (univ.filter fun y : C => q u.val y = -1).Nonempty from
        ⟨x, mem_filter.mpr ⟨mem_univ _, k⟩⟩)
      unfold size at zero
      omega
    let e := Fintype.equivFin (fixedSubcode C p)
    let g (d : D) := if e d < e (d+u) then size d.val else 0
    have pair (d : D) : size d.val = g d + g (d+u) := by
      have inv : size (d+u).val = size d.val := by simp only [size, a.linear, pos, mul_one]
      have eq : d+u+u = d := by
        apply Subtype.ext
        change d.val+u.val+u.val = d.val
        rw [add_assoc, twice, add_zero]
      have ne : e d ≠ e (d+u) := e.injective.ne (by simpa using hu)
      simp only [g, eq, inv]
      rcases lt_or_gt_of_ne ne with l|l <;> simp [l, not_lt.mpr l.le]
    have div : (32:ℤ) ∣ ∑ d : D, g d := by
      apply dvd_sum
      intro d _
      unfold g
      split
      · exact (a.counts hc hd d).1
      exact dvd_zero _
    have perm : ∑ d : D, g (d+u) = ∑ d : D, g d := Equiv.sum_comp (Equiv.addRight u) _
    simp_rw [pair] at total
    rw [sum_add_distrib, perm] at total
    omega
  · have b (d : D) : (if d = 0 then 0 else 192 : ℤ) ≤ size d.val := by
      split
      · unfold size; omega
      · exact (a.counts hc hd d).2.resolve_left (fun z => h ⟨d, by assumption, z⟩)
    have r := sum_le_sum (s := univ) fun d _ => b d
    have form (d : D) : (if d = 0 then 0 else 192 : ℤ) = 192 - if d = 0 then 192 else 0 := by
      split <;> decide
    simp only [form, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, hd, total] at r
    simp at r
    omega

end Action
end LeanPool.BinaryThreeWeight.Bias

namespace LeanPool.BinaryThreeWeight

/-- The fixed subcode of a hypothetical nine-dimensional code with
cycle type 3^16 must consist of exactly two words. -/
theorem fixed_size_two (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hw : AllowedWeights C) (p : Equiv.Perm Position) (hp : Preserves C p)
    (cube : ∀ i, p (p (p i)) = i) (free : ∀ i, p i ≠ i) :
    Nat.card (fixedSubcode C p) = 2 := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (fixedSubcode C p) := Fintype.ofFinite _
  rcases fixed_size_of_three_cycles C dim hw p hp cube free with h|h
  · exact h
  have a : Bias.Action C p := ⟨hw, hp, cube, free⟩
  rw [Nat.card_eq_fintype_card] at h
  have hc : Fintype.card C = 512 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  exact (a.exclude hc h).elim

end LeanPool.BinaryThreeWeight
