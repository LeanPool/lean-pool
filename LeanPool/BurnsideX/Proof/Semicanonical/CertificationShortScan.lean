/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationShortSides

/-! # A uniformly short initial side makes the scan stop after two labels -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A uniformly short starting side cannot have a continuation threshold
crossing. Every actual scan word starting with that side therefore ends at
relative index one, and its actual target measure is strictly below the
first threshold. -/
theorem rank_certification_scan_word_end_eq_one_of_uniformly_short
    {m n r N : ℕ} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    {a t : ℕ} {ha : a + 1 < N} {b₁ : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha b₁ threshold g mask W)
    (hshort : ∀ l q, cost ⟨a + 1, ha⟩ l b₁ q < threshold 1) :
    t = 1 ∧ ((signedOcc mask ⟨a + 1, ha⟩).2.1.length : ℚ) /
      (lengths ⟨a + 1, ha⟩ : ℚ) < threshold 1 := by
  have hcurrent : ((signedOcc mask ⟨a + 1, ha⟩).2.1.length : ℚ) /
      (lengths ⟨a + 1, ha⟩ : ℚ) = cost ⟨a + 1, ha⟩ (g a) b₁ (g (a + 2)) := by
    simpa only [← hScan.mask_eq, show a + 1 - 1 = a by omega,
      show a + 1 + 1 = a + 2 by omega, hScan.first] using
      rank_certification_measure_of_choice hTables g ⟨a + 1, ha⟩
  refine ⟨?_, by rw [hcurrent]; exact hshort _ _⟩
  by_contra hnot
  have ht : 1 < t := by have := hScan.end_pos; omega
  have hnext : a + 1 + 1 < N := by have := hScan.end_bound; omega
  have hcross := (hScan.rows 1 (by omega) ht).2
  have hturned := rank_certification_measure_after_next_choice_toggle hTables g
    ⟨a + 1, ha⟩ ⟨a + 1 + 1, hnext⟩ rfl
  have hturned' :
      ((signedOcc (if (⟨a + 1 + 1, hnext⟩ : Fin N) ∈ mask then mask.erase ⟨a + 1 + 1, hnext⟩
        else insert ⟨a + 1 + 1, hnext⟩ mask) ⟨a + 1, ha⟩).2.1.length : ℚ) /
        (lengths ⟨a + 1, ha⟩ : ℚ) = cost ⟨a + 1, ha⟩ (g a) b₁ (!(g (a + 2))) := by
    simpa only [← hScan.mask_eq, show a + 1 - 1 = a by omega,
      show a + 1 + 1 = a + 2 by omega, hScan.first] using hturned
  rw [hturned'] at hcross
  exact lt_asymm hcross (hshort _ _)

/-- At thresholds at least n/2+77, one orientation yields an actual
two-label scan word whose first target measure is strictly below threshold.
This is the numerical short-side conclusion; no initial nonisolation or
paper certification property is asserted here. -/
theorem exists_rank_certification_short_scan_word {m n r N : ℕ}
    {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (a : ℕ) (ha : a + 1 < N) (threshold : ℕ → ℚ)
    (hthreshold : (n : ℚ) / 2 + 77 ≤ threshold 1) :
    ∃ b₁ : Bool, ∃ g : ℕ → Bool, ∃ mask : Finset (Fin N), ∃ W : FreeGroup (Fin m),
      RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        a 1 ha b₁ threshold g mask W ∧
      ((signedOcc mask ⟨a + 1, ha⟩).2.1.length : ℚ) / (lengths ⟨a + 1, ha⟩ : ℚ) < threshold 1 := by
  obtain ⟨b₁, hshort⟩ := exists_rank_certification_side_below_threshold
    hTables ⟨a + 1, ha⟩ (threshold 1) hthreshold
  obtain ⟨t, g, mask, W, hScan⟩ := exists_rank_certification_scan_word hSigned hTables a ha b₁
      threshold
  obtain ⟨hend, hmeasure⟩ := rank_certification_scan_word_end_eq_one_of_uniformly_short hTables
      hScan hshort
  exact ⟨b₁, g, mask, W, by simpa only [hend] using hScan, hmeasure⟩

end BurnsideX.Proof
