/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInteriorOrientation
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerOutputInterface

/-! # Small original marks cannot fill three consecutive continuing rows -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem scan_rat_add {a b c : ℕ} (h : a + b = c) :
    (a : ℚ) + (b : ℚ) = (c : ℚ) :=
  (Nat.cast_add a b).symm.trans (congrArg (fun k : ℕ => (k : ℚ)) h)

/-- A continuing scan cannot cross the low threshold at a row whose original
measure is below 79. -/
theorem rank_certification_low_crossing_impossible_of_small_original
    {m n J : ℕ} {lengths : Fin J → ℕ}
    {signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {j : Fin J} (hSmall : cost j false false false < 79)
    {low : ℚ} (hLow : 141 ≤ low) (hUpper : low ≤ (n : ℚ) - 171)
    (l own q : Bool) (hActual : cost j l own q ≤ low)
    (hOpposite : low < cost j l own (!q)) : False := by
  have hFalse (l z : Bool) : cost j l false z < 141 := calc
    cost j l false z < cost j false false false + 62 := (hTables.diameter j false l z false false).1
    _ < 79 + 62 := add_lt_add_left hSmall 62
    _ = 141 := scan_rat_add (show (79 : ℕ) + 62 = 141 from rfl)
  cases own with
  | false =>
    exact (hFalse l (!q)).not_ge (hLow.trans hOpposite.le)
  | true =>
    have hClose : (141 : ℚ) + low ≤ (n : ℚ) - 30 := by
      apply (le_sub_iff_add_le).mpr
      have hSum : (141 : ℚ) + 30 = 171 := scan_rat_add (show (141 : ℕ) + 30 = 171 from rfl)
      rw [add_comm 141 low, add_assoc, hSum]
      exact (le_sub_iff_add_le).mp hUpper
    have hPair := (hTables.complement_budget j l q).1
    exact hPair.not_ge ((add_lt_add_of_lt_of_le (hFalse l q) hActual).le.trans hClose)

/-- The actual scan's three-small-original-row obstruction only needs bounds
on its low threshold. The high threshold agrees with the ordinary policy. -/
theorem rank_certification_scan_false_of_three_small_original_rows_of_low_bounds
    {m n r J : ℕ}
    {lengths : Fin J → ℕ} {words : Finset (Fin J) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {low : ℚ} (hLow : 141 ≤ low) (hUpper : low ≤ (n : ℚ) - 171)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => low + if rankCertificationSequence q then 31 else 0) g mask T)
    (base : ℕ) (hbase : start < base) (hinside : base + 2 < start + t)
    (hSmall : ∀ q (_hqlo : base ≤ q) (hqhi : q ≤ base + 2),
      cost ⟨q, (hqhi.trans_lt hinside).trans hScan.end_bound⟩ false false false < 79) : False := by
  have hHigh (q : ℕ) (hqlo : base ≤ q) (hqhi : q ≤ base + 2) :
      rankCertificationSequence (q - start) = true := by
    have hStart : start < q := hbase.trans_le hqlo
    have hEnd : q < start + t := hqhi.trans_lt hinside
    have hcut : start + (q - start) = q := Nat.add_sub_of_le hStart.le
    have hcut' : start + (q - start) + 1 = q + 1 := congrArg (· + 1) hcut
    have hQty : 1 ≤ q - start := Nat.sub_pos_of_lt hStart
    have hWithin : q - start < t := Nat.lt_of_add_lt_add_left (hcut.le.trans_lt hEnd)
    have hrows := hScan.rows (q - start) hQty hWithin
    dsimp only at hrows
    let j : Fin J := ⟨q, hEnd.trans hScan.end_bound⟩
    let k : Fin J := ⟨q + 1, (Nat.succ_le_of_lt hEnd).trans_lt hScan.end_bound⟩
    have hvalue := rank_certification_measure_of_choice hTables g j
    have hflip := rank_certification_measure_after_next_choice_toggle hTables g j k rfl
    rw [← hScan.mask_eq] at hvalue hflip
    change ((signedOcc mask ⟨q, _⟩).2.1.length : ℚ) / lengths ⟨q, _⟩ =
      cost j (g (q - 1)) (g q) (g (q + 1)) at hvalue
    change ((signedOcc (if ⟨q + 1, _⟩ ∈ mask then mask.erase ⟨q + 1, _⟩ else
      insert ⟨q + 1, _⟩ mask) ⟨q, _⟩).2.1.length : ℚ) / lengths ⟨q, _⟩ =
      cost j (g (q - 1)) (g q) (!(g (q + 1))) at hflip
    have hrows' :
        cost j (g (q - 1)) (g q) (g (q + 1)) ≤
          low + (if rankCertificationSequence (q - start) then 31 else 0) ∧
        low + (if rankCertificationSequence (q - start) then 31 else 0) <
          cost j (g (q - 1)) (g q) (!(g (q + 1))) := by
      simpa only [hcut, hcut', hvalue, hflip] using hrows
    cases hs : rankCertificationSequence (q - start) with
    | true => rfl
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false, add_zero] at hrows'
      exact (rank_certification_low_crossing_impossible_of_small_original hTables
        (hSmall q hqlo hqhi) hLow hUpper _ _ _ hrows'.1 hrows'.2).elim
  let first := base - start
  obtain ⟨j, hj, hne⟩ := rankCertificationSequence_spec exists_overlapFree_binary first 1
    (Nat.succ_pos 0)
  have h0 : rankCertificationSequence (first + j) = true := by
    have h := hHigh (base + j) (Nat.le_add_right _ _)
      ((Nat.add_le_add_left hj _).trans (Nat.le_succ _))
    rw [Nat.sub_add_comm hbase.le] at h
    exact h
  have h1 : rankCertificationSequence (first + 1 + j) = true := by
    have hStart := hbase.le.trans (Nat.le_succ base)
    have h := hHigh (base + 1 + j) ((Nat.le_succ base).trans (Nat.le_add_right _ _))
      (Nat.add_le_add_left hj _)
    rw [Nat.sub_add_comm hStart] at h
    change rankCertificationSequence (base + 1 - start + j) = true at h
    rw [Nat.sub_add_comm hbase.le] at h
    exact h
  exact hne (h0.trans h1.symm)

/-- Three small original rows contradict the ordinary scan at cutoff 491. -/
theorem rank_certification_scan_false_of_three_small_original_rows
    {m n r J : ℕ} (hbound : 491 ≤ n)
    {lengths : Fin J → ℕ} {words : Finset (Fin J) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)
    (base : ℕ) (hbase : start < base) (hinside : base + 2 < start + t)
    (hSmall : ∀ q (_hqlo : base ≤ q) (hqhi : q ≤ base + 2),
      cost ⟨q, (hqhi.trans_lt hinside).trans hScan.end_bound⟩ false false false < 79) : False := by
  obtain ⟨hLower, hUpper⟩ :=
    (integral_scan_band ((Nat.le_add_right 491 0).trans hbound) rankCertificationSequence 0).1
  exact rank_certification_scan_false_of_three_small_original_rows_of_low_bounds
    hTables hLower hUpper hScan base hbase hinside hSmall

end BurnsideX.Proof
