/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationToggleBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMarginalSides
public import LeanPool.BurnsideX.ART.Semicanonical.ThresholdBands

/-! # Actual interior scan measures determine the fixed threshold trace -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)

include hSigned hTables

/-- An actual nonterminal scan value lies in the half-open band of its
binary threshold. No occurrence or choice is reconstructed from its scalar. -/
theorem rank_certification_scan_interior_value_band
    {a t : ℕ} {ha : a + 1 < N} {own : Bool} {sequence : ℕ → Bool} {base : ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own (fun q => base + if sequence q then 31 else 0) g mask W)
    (values : ℕ → ℚ)
    (hvalues : ∀ q (_hq : 1 ≤ q) (hqt : q < t),
      values q = ((signedOcc mask ⟨a + q, by have := hScan.end_bound; omega⟩).2.1.length : ℚ) /
        (lengths ⟨a + q, by have := hScan.end_bound; omega⟩ : ℚ))
    (q : ℕ) (hq : 1 ≤ q) (hqt : q < t) :
    base + (if sequence q then 31 else 0) - 31 < values q ∧
      values q ≤ base + (if sequence q then 31 else 0) := by
  let j : Fin N := ⟨a + q, by have := hScan.end_bound; omega⟩
  let k : Fin N := ⟨a + q + 1, by have := hScan.end_bound; omega⟩
  have hne : k ≠ j := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [k, j] at hv
    omega
  have hrow := hScan.rows q hq hqt
  have hlow := rank_certification_measure_gt_threshold_sub_thirtyone_of_toggle
    hSigned hTables mask k j hne (base + if sequence q then 31 else 0)
      (by simpa only [j, k] using hrow.2)
  rw [hvalues q hq hqt]
  exact ⟨hlow, hrow.1⟩

/-- A repeated window of the SAME actual interior values gives a binary
overlap. The geometric construction must provide its label period and keep
both copies, including the last comparison, away from the terminal mark. -/
theorem rank_certification_threshold_overlap_of_repeated_interior_values
    {a t : ℕ} {ha : a + 1 < N} {own : Bool} {sequence : ℕ → Bool} {base : ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own (fun q => base + if sequence q then 31 else 0) g mask W)
    (values : ℕ → ℚ)
    (hvalues : ∀ q (_hq : 1 ≤ q) (hqt : q < t),
      values q = ((signedOcc mask ⟨a + q, by have := hScan.end_bound; omega⟩).2.1.length : ℚ) /
        (lengths ⟨a + q, by have := hScan.end_bound; omega⟩ : ℚ))
    (start period : ℕ) (hstart : 1 ≤ start) (hend : start + 2 * period < t)
    (hrepeat : ∀ j, j ≤ period → values (start + j) = values (start + period + j)) :
    ∀ j, j ≤ period → sequence (start + j) = sequence (start + period + j) := by
  apply threshold_sequence_overlap_of_repeated_band_values sequence values base 31 start period
  · intro q hq hqt
    exact rank_certification_scan_interior_value_band hSigned hTables hScan values hvalues
      q (by omega) (by omega)
  · exact hrepeat

end

end BurnsideX.Proof
