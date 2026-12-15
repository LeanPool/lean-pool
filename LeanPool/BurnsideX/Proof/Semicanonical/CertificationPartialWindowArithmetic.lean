/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.OrdinaryScanBand

/-! # Arithmetic and binary-sequence reserves for partial matching windows -/

@[expose] public section

namespace BurnsideX.Proof

/-- Every pair of rows in a full translation window lies before the
terminal scan index, and hence defines actual finite labels. -/
theorem full_row_window_index_bounds {a N t first period q : ℕ}
    (hscan : a + t < N) (hinside : first + 2 * period < t)
    (hq : q ≤ first + period) : a + q < N ∧ a + (q + period) < N := by
  have heq : first + period + period = first + 2 * period := by
    rw [Nat.add_assoc, Nat.two_mul]
  have hqp : q + period < t :=
    ((Nat.add_le_add_right hq period).trans_eq heq).trans_lt hinside
  exact ⟨(Nat.add_lt_add_left ((Nat.le_add_right q period).trans_lt hqp) a).trans hscan,
    (Nat.add_lt_add_left hqp a).trans hscan⟩

/-- Cross-table orientation exclusion needs a sum of thresholds, rather
than two separate lower bounds. The 62-period scalar transfer suffices
if their sum pays n+92; a 61-period transfer only needs n+91. -/
theorem partial_table_high_pair_exclusion
    {n lowU lowV x y z transport : ℚ}
    (hU : lowU < x) (hV : lowV < z)
    (hmove : x ≤ y + transport) (hface : y + z < n + 30)
    (hpay : n + (30 + transport) ≤ lowU + lowV) : False := by
  have h := add_lt_add hU hV
  have hupper : x + z < n + (30 + transport) := calc
    _ ≤ (y + transport) + z := add_le_add hmove le_rfl
    _ = (y + z) + transport := add_right_comm _ _ _
    _ < (n + 30) + transport := add_lt_add_of_lt_of_le hface le_rfl
    _ = _ := add_assoc _ _ _
  exact hupper.not_ge (hpay.trans h.le)

/-- Shift the repeated full-row window one label to the right. At
label-period at least three, the final right neighbour still lies in
the two-period translation range and both windows fit the three-period
interior. This permits avoiding the unmatched boundary row entirely. -/
theorem shifted_full_row_window_room {p base q : ℕ}
    (hp : 3 ≤ p) (hq : q ≤ base + p + 2) :
    q + 1 ≤ base + 2 * p ∧ q + 1 + p ≤ base + 3 * p ∧
      base + 2 + 2 * p ≤ base + 3 * p := by
  have hextra : p + 3 ≤ 2 * p := by
    rw [Nat.two_mul]
    exact Nat.add_le_add_left hp p
  have hq' : q + 1 ≤ base + 2 * p := by
    refine (Nat.add_le_add_right hq 1).trans ?_
    rw [Nat.add_assoc (base+p) 2 1, Nat.add_assoc base p 3]
    exact Nat.add_le_add_left hextra base
  have hp3 : 2 * p + p = 3 * p := by rw [← Nat.succ_mul]
  refine ⟨hq', ?_, ?_⟩
  · rw [← hp3, ← Nat.add_assoc]
    exact Nat.add_le_add_right hq' p
  · rw [← hp3, Nat.add_assoc base 2, Nat.add_comm 2 (2 * p)]
    exact Nat.add_le_add_left (Nat.add_le_add_left ((Nat.le_succ 2).trans hp) _) _

/-- No overlap-free binary sequence has three equal bits in a stride-two
five-position window. Each intervening bit would have to be the opposite
bit (otherwise a triple), so the entire window would be an overlap. -/
theorem overlap_free_no_three_at_stride_two (s : ℕ → Bool)
    (hs : ∀ start period, 0 < period →
      ∃ j, j ≤ period ∧ s (start + j) ≠ s (start + period + j))
    (a : ℕ) (h₂ : s a = s (a + 2)) (h₄ : s (a + 2) = s (a + 4)) : False := by
  have noTriple (q : ℕ) (h₁ : s q = s (q + 1)) (h₂ : s (q + 1) = s (q + 2)) : False := by
    obtain ⟨i, hi, hne⟩ := hs q 1 (Nat.succ_pos 0)
    cases i with
    | zero => exact hne h₁
    | succ i =>
      have hz : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hi)
      subst i
      exact hne h₂
  have h₁n : s (a + 1) ≠ s a := by
    intro h
    exact noTriple a h.symm (h.trans h₂)
  have h₃n : s (a + 3) ≠ s (a + 2) := by
    intro h
    exact noTriple (a + 2) h.symm (h.trans h₄)
  have h₁₃ : s (a + 1) = s (a + 3) :=
    (Bool.eq_not_of_ne h₁n).trans (h₂ ▸ (Bool.eq_not_of_ne h₃n).symm)
  obtain ⟨i, hi, hne⟩ := hs a 2 (Nat.succ_pos 1)
  cases i with
  | zero => exact hne h₂
  | succ i =>
    cases i with
    | zero => exact hne h₁₃
    | succ i =>
      have hz : i = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi))
      subst i
      exact hne h₄

theorem overlap_free_after_two_low (s : ℕ → Bool)
    (hs : ∀ start period, 0 < period →
      ∃ j, j ≤ period ∧ s (start + j) ≠ s (start + period + j))
    (a : ℕ) (h₀ : s a = false) (h₁ : s (a + 1) = false) :
    s (a + 2) = true := by
  cases h₂ : s (a + 2)
  · obtain ⟨j, hj, hne⟩ := hs a 1 (Nat.succ_pos 0)
    cases j with
    | zero => exact (hne (h₀.trans h₁.symm)).elim
    | succ j =>
      have hz : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hj)
      subst j
      exact (hne (h₁.trans h₂.symm)).elim
  · rfl

/-- Two lower thresholds pay one left cut, while one high threshold
pays both. These are independent of the parity of the exponent. -/
theorem natural_half_partial_table_reserves (n : ℕ) :
    let low := ((n / 2 : ℕ) : ℚ) + 46
    (n : ℚ) + 61 ≤ low + low ∧ (n : ℚ) + 92 ≤ low + (low + 31) := by
  let h := n / 2
  have hn : n ≤ h + h + 1 := by
    rw [← Nat.two_mul]
    calc
      n = n % 2 + 2 * h := (Nat.mod_add_div n 2).symm
      _ = 2 * h + n % 2 := Nat.add_comm _ _
      _ ≤ 2 * h + 1 := Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos 1))) _
  have h46 : 46 + 46 = (92 : ℚ) := (Nat.cast_add 46 46).symm
  have h91 : (n : ℚ) + 91 ≤ ((h : ℚ) + 46) + ((h : ℚ) + 46) := by
    rw [add_add_add_comm, h46]
    have hQ : (n : ℚ) ≤ (h : ℚ) + ↑h + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℚ)).mpr hn
    have h92 : (1 : ℚ) + 91 = 92 := (Nat.cast_add 1 91).symm
    simpa only [add_assoc, h92] using add_le_add hQ (le_refl (91 : ℚ))
  constructor
  · exact (add_le_add le_rfl (show (61 : ℚ) ≤ 91 from Nat.cast_le.mpr (Nat.le_add_right 61
      30))).trans h91
  · have h92' : (92 : ℚ) ≤ 91 + 31 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℚ)).mpr (show 92 ≤ 91 + 31 from Nat.le_add_right 92 30)
    rw [← add_assoc]
    exact (add_le_add le_rfl h92').trans (by
      rw [← add_assoc]
      exact add_le_add h91 le_rfl)

end BurnsideX.Proof
