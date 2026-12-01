/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSideComparison

/-! # A high certification outcome uniformly excludes its initial side -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {lengths : Fin N → ℕ}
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

include hTables hScan

/-- If the actual scan ends high, some configuration of its first chosen
side is already above the first threshold. For a longer scan its first
continuation crossing supplies that configuration, irrespective of its
later thresholds. -/
theorem rank_certification_high_scan_has_large_first_configuration
    (hhigh : threshold t <
      ((signedOcc mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
        (lengths ⟨a + t, hScan.end_bound⟩ : ℚ)) :
    ∃ l q : Bool, threshold 1 < cost ⟨a + 1, ha⟩ l b₁ q := by
  by_cases ht : t = 1
  · have hcurrent : ((signedOcc mask ⟨a + 1, ha⟩).2.1.length : ℚ) /
        (lengths ⟨a + 1, ha⟩ : ℚ) = cost ⟨a + 1, ha⟩ (g a) b₁ (g (a + 2)) := by
      simpa only [← hScan.mask_eq, show a + 1 - 1 = a by omega,
        show a + 1 + 1 = a + 2 by omega, hScan.first] using
        rank_certification_measure_of_choice hTables g ⟨a + 1, ha⟩
    exact ⟨g a, g (a + 2), by simpa only [ht, hcurrent] using hhigh⟩
  · have htlong : 1 < t := by have := hScan.end_pos; omega
    have hnext : a + 1 + 1 < N := by have := hScan.end_bound; omega
    have hcross := (hScan.rows 1 (by omega) htlong).2
    have hturned := rank_certification_measure_after_next_choice_toggle hTables g
      ⟨a + 1, ha⟩ ⟨a + 1 + 1, hnext⟩ rfl
    have hturned' :
        ((signedOcc (if (⟨a + 1 + 1, hnext⟩ : Fin N) ∈ mask then mask.erase ⟨a + 1 + 1, hnext⟩
          else insert ⟨a + 1 + 1, hnext⟩ mask) ⟨a + 1, ha⟩).2.1.length : ℚ) /
          (lengths ⟨a + 1, ha⟩ : ℚ) = cost ⟨a + 1, ha⟩ (g a) b₁ (!(g (a + 2))) := by
      simpa only [← hScan.mask_eq, show a + 1 - 1 = a by omega,
        show a + 1 + 1 = a + 2 by omega, hScan.first] using hturned
    rw [hturned'] at hcross
    exact ⟨g a, !(g (a + 2)), hcross⟩

/-- At the paper's threshold range, an uncertified starting side is
strictly longer than every configuration of its opposite side. The
comparison is uniform over independent admissible neighbour choices. -/
theorem rank_certification_high_scan_side_uniformly_dominated
    (hthreshold : (n : ℚ) / 2 + 77 ≤ threshold 1)
    (hhigh : threshold t <
      ((signedOcc mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
        (lengths ⟨a + t, hScan.end_bound⟩ : ℚ)) :
    ∀ l q l' q' : Bool,
      cost ⟨a + 1, ha⟩ l' (!b₁) q' < cost ⟨a + 1, ha⟩ l b₁ q := by
  obtain ⟨l₀, q₀, hlarge⟩ :=
    rank_certification_high_scan_has_large_first_configuration hTables hScan hhigh
  intro l q l' q'
  exact rank_certification_side_gt_of_large_measure hTables ⟨a + 1, ha⟩ l₀ b₁ q₀
    (hthreshold.trans hlarge.le) l q l' q'

/-- Any admissible comparison favoring the starting side rules out a high
terminal outcome. Thus a minimum selected from nonempty actual candidate
sets must lie on the certified side, without assuming a winner definition. -/
theorem rank_certification_scan_terminal_low_of_side_comparison
    (hthreshold : (n : ℚ) / 2 + 77 ≤ threshold 1)
    (l q l' q' : Bool)
    (hcomparison : cost ⟨a + 1, ha⟩ l b₁ q ≤ cost ⟨a + 1, ha⟩ l' (!b₁) q') :
    ((signedOcc mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
      (lengths ⟨a + t, hScan.end_bound⟩ : ℚ) ≤ threshold t := by
  by_contra hnot
  have hdominated := rank_certification_high_scan_side_uniformly_dominated
    hTables hScan hthreshold (lt_of_not_ge hnot) l q l' q'
  exact (not_lt_of_ge hcomparison) hdominated

end

end BurnsideX.Proof
