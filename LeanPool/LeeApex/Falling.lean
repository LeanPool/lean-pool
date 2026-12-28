/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

/-! From a second - moment lower bound to falling factorial moments. -/

@[expose] public section

namespace Apex
open Finset

variable {I : Type} [Fintype I]

private theorem falling_step (d k : ℕ) :
    ((d : ℝ) - k) * (d.descFactorial k : ℝ) ≤ (d.descFactorial (k + 1) : ℝ) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases le_total k d with h | h
  · exact (Nat.cast_sub h).symm.le
  · exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)

/-- After removing the first factor, the other factors are monotone in the degree.
Compare them at the integer just below the threshold. -/
private theorem floor_weight (d k : ℕ) (s : ℝ) :
    ((d : ℝ) ^ 2 - s * d) * ((⌊s⌋₊-1).descFactorial k : ℝ) ≤
      ((d : ℝ) - s) * (d.descFactorial (k + 1) : ℝ) := by
  have he : d.descFactorial (k + 1) = d * (d - 1).descFactorial k := by
    cases d with
    | zero => rw [Nat.zero_descFactorial_succ, zero_mul]
    | succ d => exact Nat.succ_descFactorial_succ _ _
  rw [he, Nat.cast_mul, ← mul_assoc, show (d : ℝ) ^ 2 - s * d = ((d : ℝ) - s) * d by ring]
  rcases le_total s (d : ℝ) with h | h
  · exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.descFactorial_le k (Nat.sub_le_sub_right (Nat.floor_le_of_le h) 1)))
      (mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg _))
  · exact mul_le_mul_of_nonpos_left
      (Nat.cast_le.mpr (Nat.descFactorial_le k (Nat.sub_le_sub_right (Nat.le_floor h) 1)))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Nat.cast_nonneg _))

private theorem surplus (d : I → ℕ) {s : ℝ}
    (hm : (Fintype.card I : ℝ) * s ^ 2 ≤ ∑ i, (d i : ℝ) ^ 2) :
    0 ≤ ∑ i, ((d i : ℝ) ^ 2 - s * d i) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    (show (d i : ℝ) ^ 2 - s ^ 2 ≤ 2 * ((d i : ℝ) ^ 2 - s * d i) by
      linarith only [sq_nonneg ((d i : ℝ) - s)])
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  linarith only [h, hm]

private theorem weighted_surplus (d : I → ℕ) {s : ℝ}
    (hm : (Fintype.card I : ℝ) * s ^ 2 ≤ ∑ i, (d i : ℝ) ^ 2) {k : ℕ} (hk : 0 < k) :
    0 ≤ ∑ i, ((d i : ℝ) - s) * ((d i).descFactorial k : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := mul_nonneg (surplus d hm) (Nat.cast_nonneg (α := ℝ) ((⌊s⌋₊-1).descFactorial j))
  rw [sum_mul] at h
  exact h.trans (sum_le_sum fun i _ => floor_weight (d i) j s)

private theorem falling_two (d : I → ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hm : (Fintype.card I : ℝ) * s ^ 2 ≤ ∑ i, (d i : ℝ) ^ 2) :
    (Fintype.card I : ℝ) * (∏ i ∈ range 2, max (s - i) 0) ≤
      ∑ i, ((d i).descFactorial 2 : ℝ) := by
  rw [prod_range_succ, prod_range_one, Nat.cast_zero, sub_zero, max_eq_left hs, Nat.cast_one]
  rcases le_total s 1 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, mul_zero]
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [max_eq_left (sub_nonneg.mpr h)]
  apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le h)).mp
  have hstep := sum_le_sum (s := univ) fun i _ =>
    (show (s - 1) * (d i : ℝ) ^ 2 + ((d i : ℝ) ^ 2 - s * d i) ≤ s * ((d i).descFactorial 2 : ℝ) by
      have hi := mul_le_mul_of_nonneg_left (falling_step (d i) 1) hs
      rw [Nat.descFactorial_one, Nat.cast_one] at hi
      linarith only [hi])
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hstep
  have hbase := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h)
  linarith only [hstep, hbase, surplus d hm]

theorem falling_sum (d : I → ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hm : (Fintype.card I : ℝ) * s ^ 2 ≤ ∑ i, (d i : ℝ) ^ 2) (t : ℕ) (ht : 2 ≤ t) :
    (Fintype.card I : ℝ) * (∏ i ∈ range t, max (s - i) 0) ≤
      ∑ i, ((d i).descFactorial t : ℝ) := by
  induction t, ht using Nat.le_induction with
  | base => exact falling_two d hs hm
  | succ k hk ih =>
    rw [prod_range_succ]
    rcases le_total s (k : ℝ) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, mul_zero]
      exact sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [max_eq_left (sub_nonneg.mpr h), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h)).trans ?_
    have hw := weighted_surplus d hm (show 0 < k by omega)
    refine (le_add_of_nonneg_right hw).trans ?_
    rw [sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      linarith only [falling_step (d i) k]

end Apex
