/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.IntegralMeasureBounds

/-! # Threshold interval for ordinary certification -/

@[expose] public section

namespace BurnsideX.Proof

/-- Complement the whole binary sequence when necessary to make its first
scan bit high. Every unequal pair remains unequal. -/
def firstHighSequence (raw : ℕ → Bool) (q : ℕ) : Bool :=
  if raw 1 then raw q else !(raw q)

theorem firstHighSequence_one (raw : ℕ → Bool) :
    firstHighSequence raw 1 = true := by
  cases h : raw 1
  · simp only [firstHighSequence, h, Bool.false_eq_true, ite_false, Bool.not_false]
  · simp only [firstHighSequence, h, ite_true]

theorem firstHighSequence_ne {raw : ℕ → Bool} {i j : ℕ}
    (hne : raw i ≠ raw j) : firstHighSequence raw i ≠ firstHighSequence raw j := by
  unfold firstHighSequence
  cases h : raw 1
  · simp only [Bool.false_eq_true, ite_false]
    intro heq
    exact hne (by simpa only [Bool.not_not] using congrArg Bool.not heq)
  · simpa only [h, ite_true] using hne

theorem firstHighSequence_overlap_free (raw : ℕ → Bool)
    (hraw : ∀ start p, 0 < p → ∃ j, j ≤ p ∧ raw (start + j) ≠ raw (start + p + j)) :
    ∀ start p, 0 < p → ∃ j, j ≤ p ∧
      firstHighSequence raw (start + j) ≠ firstHighSequence raw (start + p + j) := by
  intro start p hp
  obtain ⟨j, hj, hne⟩ := hraw start p hp
  exact ⟨j, hj, firstHighSequence_ne hne⟩

/-- The single ordinary policy uses a natural half and retains the full
31-period separation between its two threshold values. -/
abbrev integralScanThreshold (n : ℕ) (sequence : ℕ → Bool) (q : ℕ) : ℚ :=
  ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0

theorem integral_scan_floor (n : ℕ) (s : ℕ → Bool) (q : ℕ) :
    ((n / 2 : ℕ) : ℚ) + 46 ≤ integralScanThreshold n s q := by
  apply le_add_of_nonneg_right
  cases s q
  · exact le_rfl
  · exact Nat.cast_nonneg' (α := ℚ) 31

/-- Starting on the high bit pays for the rational-half floor used by
the unchanged high-terminal domination argument. -/
theorem integral_scan_first_floor {n : ℕ} {sequence : ℕ → Bool}
    (hfirst : sequence 1 = true) :
    (n : ℚ) / 2 + 46 ≤ integralScanThreshold n sequence 1 := by
  let h := n / 2
  have hn : n ≤ (h + 1) * 2 := by
    rw [Nat.add_mul, Nat.mul_comm h 2]
    calc
      n = n % 2 + 2 * h := (Nat.mod_add_div n 2).symm
      _ = 2 * h + n % 2 := Nat.add_comm _ _
      _ ≤ 2 * h + 1 * 2 := Nat.add_le_add_left ((Nat.mod_lt n (Nat.succ_pos 1)).le) _
  have hQ : (n : ℚ) / 2 ≤ (h : ℚ) + 1 := by
    apply (div_le_iff₀ zero_lt_two).mpr
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℚ)).mpr hn
  rw [integralScanThreshold, hfirst, ite_eq_left rfl]
  calc
    _ ≤ (h : ℚ) + 1 + 46 := add_le_add hQ le_rfl
    _ ≤ (h : ℚ) + 31 + 46 := add_le_add
      (add_le_add le_rfl (show (1 : ℚ) ≤ 31 from
        Nat.cast_le.mpr (Nat.le_add_right 1 30))) le_rfl
    _ = _ := add_right_comm _ _ _

theorem ordinary_scan_natural_half_ceiling {n : ℕ} (hn : 491 ≤ n) :
    n / 2 + 200 + 46 ≤ n := by
  have h := nat_div_two_add_le_of_twice_le_succ (a := 246)
    (show 2 * 246 ≤ n + 1 from Nat.succ_le_succ hn)
  exact (Nat.add_assoc (n / 2) 200 46).trans_le h

/-- The integral low value and both actual scan thresholds satisfy the
small-original and marginal geometric reserves from exponent 491. -/
theorem integral_scan_band {n : ℕ} (hn : 491 ≤ n) (s : ℕ → Bool) (q : ℕ) :
    (141 ≤ ((n / 2 : ℕ) : ℚ) + 46 ∧
      ((n / 2 : ℕ) : ℚ) + 46 ≤ (n : ℚ) - 171) ∧
      140 ≤ integralScanThreshold n s q ∧ integralScanThreshold n s q ≤ (n : ℚ) - 169 := by
  have ht : (141 : ℚ) ≤ ((n / 2 : ℕ) : ℚ) :=
    Nat.cast_le.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr
      ((Nat.le_add_right 282 209).trans hn))
  have hfloor : (141 : ℚ) ≤ ((n / 2 : ℕ) : ℚ) + 46 :=
    ht.trans (le_add_of_nonneg_right (Nat.cast_nonneg' 46))
  have hcap : ((n / 2 : ℕ) : ℚ) + 46 ≤ (n : ℚ) - 200 := by
    apply (le_sub_iff_add_le).mpr
    have hN := ordinary_scan_natural_half_ceiling hn
    have heq : n / 2 + 46 + 200 = n / 2 + 200 + 46 := Nat.add_right_comm _ _ _
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℚ)).mpr (heq.trans_le hN)
  have h31 : ((n / 2 : ℕ) : ℚ) + 46 + 31 ≤ (n : ℚ) - 169 := by
    apply (le_sub_iff_add_le).mpr
    rw [add_assoc, show (31 : ℚ) + 169 = 200 from (Nat.cast_add 31 169).symm]
    exact (le_sub_iff_add_le).mp hcap
  have hstep : integralScanThreshold n s q ≤ ((n / 2 : ℕ) : ℚ) + 46 + 31 := by
    apply add_le_add le_rfl
    cases s q
    · exact Nat.cast_nonneg' 31
    · exact le_rfl
  exact ⟨⟨hfloor, hcap.trans (sub_le_sub_left
    (Nat.cast_le.mpr (Nat.le_add_right 171 29)) _)⟩,
    ((Nat.cast_le (α := ℚ)).mpr (Nat.le_succ 140)).trans
      (hfloor.trans (integral_scan_floor n s q)), hstep.trans h31⟩

private theorem scan_rat_add {a b c : ℕ} (h : a + b = c) :
    (a : ℚ) + (b : ℚ) = (c : ℚ) :=
  (Nat.cast_add a b).symm.trans (congrArg (fun k : ℕ => (k : ℚ)) h)

private theorem scan_rat_mul {a b c : ℕ} (h : a * b = c) :
    (a : ℚ) * (b : ℚ) = (c : ℚ) :=
  (Nat.cast_mul a b).symm.trans (congrArg (fun k : ℕ => (k : ℚ)) h)

private theorem scan_rat_half_compare {n a : ℕ} : (a : ℚ) ≤ (n : ℚ) / 2 ↔ a * 2 ≤ n := by
  rw [le_div_iff₀ zero_lt_two, ← Nat.cast_ofNat (R := ℚ) (n := 2), ← Nat.cast_mul, Nat.cast_le]

/-- The short-scan floor and the marginal-row ceiling leave a nonempty interval
for the low threshold exactly from exponent 492 onward. -/
theorem rank_ordinary_scan_low_window_nonempty (n : ℕ) :
    (n : ℚ) / 2 + 46 ≤ (n : ℚ) - 200 ↔ 492 ≤ n := by
  have hSum : (46 : ℚ) + 200 = 246 :=
    scan_rat_add (show (46 : ℕ) + 200 = 246 from rfl)
  have hHalf : (246 : ℚ) ≤ (n : ℚ) / 2 ↔ 492 ≤ n :=
    scan_rat_half_compare (a := 246)
  calc
    (n : ℚ) / 2 + 46 ≤ (n : ℚ) - 200 ↔
        (n : ℚ) / 2 + 46 + 200 ≤ (n : ℚ) := le_sub_iff_add_le
    _ ↔ (n : ℚ) / 2 + 246 ≤ (n : ℚ) / 2 + (n : ℚ) / 2 := by
      rw [add_assoc, hSum, add_halves]
    _ ↔ (246 : ℚ) ≤ (n : ℚ) / 2 := add_le_add_iff_left _
    _ ↔ 492 ≤ n := hHalf

/-- The low value satisfies the small-original-row bounds, and either bit
satisfies the short continuation floor and the marginal-orientation bounds. -/
theorem rank_ordinary_scan_band {n : ℕ} {low : ℚ}
    (hFloor : (n : ℚ) / 2 + 46 ≤ low) (hCeiling : low ≤ (n : ℚ) - 200) :
    (141 ≤ low ∧ low ≤ (n : ℚ) - 171) ∧
    ∀ bit : Bool,
      (n : ℚ) / 2 + 46 ≤ low + (if bit then 31 else 0) ∧
      140 ≤ low + (if bit then 31 else 0) ∧
      low + (if bit then 31 else 0) ≤ (n : ℚ) - 169 := by
  have hn := (rank_ordinary_scan_low_window_nonempty n).mp (hFloor.trans hCeiling)
  have hHalf : (141 : ℚ) ≤ (n : ℚ) / 2 :=
    scan_rat_half_compare.mpr ((Nat.le_add_right 282 210).trans hn)
  have h141 : (141 : ℚ) ≤ low :=
    hHalf.trans ((le_add_of_nonneg_right (Nat.cast_nonneg' (α := ℚ) 46)).trans hFloor)
  have h140 : (140 : ℚ) ≤ low := ((Nat.cast_le (α := ℚ)).mpr (Nat.le_succ 140)).trans h141
  have h169 : (169 : ℚ) ≤ 200 := (Nat.cast_le (α := ℚ)).mpr (Nat.le_add_right 169 31)
  have h171 : (171 : ℚ) ≤ 200 := (Nat.cast_le (α := ℚ)).mpr (Nat.le_add_right 171 29)
  have h31 : low + 31 ≤ (n : ℚ) - 169 := by
    apply le_sub_iff_add_le.mpr
    have hSum : (31 : ℚ) + 169 = 200 := scan_rat_add (show (31 : ℕ) + 169 = 200 from rfl)
    rw [add_assoc, hSum]
    exact le_sub_iff_add_le.mp hCeiling
  refine ⟨⟨h141, hCeiling.trans (sub_le_sub_left h171 _)⟩, ?_⟩
  intro bit
  cases bit with
  | false =>
    simpa only [Bool.false_eq_true, ite_false, add_zero] using
      And.intro hFloor (And.intro h140 (hCeiling.trans (sub_le_sub_left h169 _)))
  | true =>
    have hStep : low ≤ low + 31 := le_add_of_nonneg_right (Nat.cast_nonneg' (α := ℚ) 31)
    simpa only [ite_true] using And.intro (hFloor.trans hStep) (And.intro (h140.trans hStep) h31)

/-- An affine low threshold using the upper edge of the admissible interval
at the minimum exponent, and remaining admissible at all greater exponents. -/
theorem rank_ordinary_scan_low_for_cutoff {cutoff n : ℕ}
    (hCutoff : 492 ≤ cutoff) (hn : cutoff ≤ n) :
    (n : ℚ) / 2 + 46 ≤ (n : ℚ) / 2 + ((cutoff : ℚ) - 400) / 2 ∧
      (n : ℚ) / 2 + ((cutoff : ℚ) - 400) / 2 ≤ (n : ℚ) - 200 := by
  have h92 : (46 : ℚ) * 2 = 92 := scan_rat_mul (show (46 : ℕ) * 2 = 92 from rfl)
  have h492 : (92 : ℚ) + 400 = 492 := scan_rat_add (show (92 : ℕ) + 400 = 492 from rfl)
  have h400 : (200 : ℚ) * 2 = 400 := scan_rat_mul (show (200 : ℕ) * 2 = 400 from rfl)
  constructor
  · apply add_le_add_right
    apply (le_div_iff₀ zero_lt_two).mpr
    rw [h92, le_sub_iff_add_le, h492]
    exact Nat.cast_le.mpr hCutoff
  · have hDiv : (400 : ℚ) / 2 = 200 := (div_eq_iff (ne_of_gt zero_lt_two)).mpr h400.symm
    calc
      _ ≤ (n : ℚ) / 2 + ((n : ℚ) - 400) / 2 :=
        add_le_add_right (div_le_div_of_nonneg_right
          (sub_le_sub_right (Nat.cast_le.mpr hn) 400) zero_le_two) _
      _ = (n : ℚ) - 200 := by rw [sub_div, hDiv, ← add_sub_assoc, add_halves]

/-- Both scan policies at cutoff 495 use low offset 95/2. -/
theorem rank_ordinary_scan_low_495 {n : ℕ} (hn : 495 ≤ n) :
    (n : ℚ) / 2 + 46 ≤ (n : ℚ) / 2 + 95 / 2 ∧
      (n : ℚ) / 2 + 95 / 2 ≤ (n : ℚ) - 200 := by
  have hDiff : (495 : ℚ) - 400 = 95 :=
    sub_eq_iff_eq_add.mpr (scan_rat_add (show (95 : ℕ) + 400 = 495 from rfl)).symm
  simpa only [Nat.cast_ofNat, hDiff] using
    rank_ordinary_scan_low_for_cutoff (cutoff := 495) (Nat.le_add_right 492 3) hn

/-- Both scan policies at cutoff 493 use low offset 93/2. -/
theorem rank_ordinary_scan_low_493 {n : ℕ} (hn : 493 ≤ n) :
    (n : ℚ) / 2 + 46 ≤ (n : ℚ) / 2 + 93 / 2 ∧
      (n : ℚ) / 2 + 93 / 2 ≤ (n : ℚ) - 200 := by
  have hDiff : (493 : ℚ) - 400 = 93 :=
    sub_eq_iff_eq_add.mpr (scan_rat_add (show (93 : ℕ) + 400 = 493 from rfl)).symm
  simpa only [Nat.cast_ofNat, hDiff] using
    rank_ordinary_scan_low_for_cutoff (cutoff := 493) (Nat.le_succ 492) hn

end BurnsideX.Proof
