/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationShortScan
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMarginalSides

/-! # Immediate high outcomes and both orientations of a marginal label -/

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

/-- A uniformly high starting orientation cannot occur in a continuing
scan, whose current first member would have to be low. Every actual scan
therefore stops at one, with its first selected side strictly high. -/
theorem rank_certification_scan_word_end_eq_one_of_uniformly_high
    (hhigh : ∀ l q, threshold 1 < cost ⟨a + 1, ha⟩ l b₁ q) :
    t = 1 ∧ threshold 1 < ((signedOcc mask ⟨a + 1, ha⟩).2.1.length : ℚ) /
      (lengths ⟨a + 1, ha⟩ : ℚ) := by
  have hcurrent : ((signedOcc mask ⟨a + 1, ha⟩).2.1.length : ℚ) /
      (lengths ⟨a + 1, ha⟩ : ℚ) = cost ⟨a + 1, ha⟩ (g a) b₁ (g (a + 2)) := by
    simpa only [← hScan.mask_eq, show a + 1 - 1 = a by omega,
      show a + 1 + 1 = a + 2 by omega, hScan.first] using
      rank_certification_measure_of_choice hTables g ⟨a + 1, ha⟩
  have hfirstHigh : threshold 1 < ((signedOcc mask ⟨a + 1, ha⟩).2.1.length : ℚ) /
      (lengths ⟨a + 1, ha⟩ : ℚ) := by
    rw [hcurrent]
    exact hhigh _ _
  refine ⟨?_, hfirstHigh⟩
  by_contra hnot
  have ht : 1 < t := by have := hScan.end_pos; omega
  exact (not_le_of_gt hfirstHigh) (hScan.rows 1 (by omega) ht).1

/-- The opposite orientation of a side with a sub-78 configuration ends
immediately high. This is a status statement about actual scan words and
does not assert a birth or deletion correspondence. -/
theorem rank_certification_marginal_opposite_scan_word_end_eq_one_high
    (l q : Bool) (hsmall : cost ⟨a + 1, ha⟩ l (!b₁) q < 78)
    (hlow : 140 ≤ threshold 1) (hhigh : threshold 1 ≤ (n : ℚ) - 169) :
    t = 1 ∧ threshold 1 < ((signedOcc mask ⟨a + 1, ha⟩).2.1.length : ℚ) /
      (lengths ⟨a + 1, ha⟩ : ℚ) := by
  apply rank_certification_scan_word_end_eq_one_of_uniformly_high hTables hScan
  simpa only [Bool.not_not] using
    (rank_certification_marginal_side_threshold_bounds hTables ⟨a + 1, ha⟩ l (!b₁) q
      hsmall (threshold 1) hlow hhigh).2

/-- Every proper interior label is nonmarginal in both orientations and
at every neighbour configuration. A marginal selected side is uniformly
low, contradicting continuation; a marginal opposite side makes the
selected side uniformly high. -/
theorem rank_certification_scan_interior_not_marginal
    (q : ℕ) (hq : 1 ≤ q) (hqt : q < t)
    (hlow : 140 ≤ threshold q) (hhigh : threshold q ≤ (n : ℚ) - 169)
    (l own right : Bool) :
    78 ≤ cost ⟨a + q, by have := hScan.end_bound; omega⟩ l own right := by
  by_contra hnot
  have hsmall : cost ⟨a + q, by have := hScan.end_bound; omega⟩ l own right < 78 :=
    lt_of_not_ge hnot
  obtain ⟨hshort, hlong⟩ := rank_certification_marginal_side_threshold_bounds hTables
    ⟨a + q, by have := hScan.end_bound; omega⟩ l own right hsmall (threshold q) hlow hhigh
  have hcross := hScan.rows q hq hqt
  dsimp only at hcross
  have hcurrent := rank_certification_measure_of_choice hTables g
    ⟨a + q, by have := hScan.end_bound; omega⟩
  have hturned := rank_certification_measure_after_next_choice_toggle hTables g
    ⟨a + q, by have := hScan.end_bound; omega⟩
    ⟨a + q + 1, by have := hScan.end_bound; omega⟩ rfl
  rw [← hScan.mask_eq] at hcurrent hturned
  rw [hcurrent, hturned] at hcross
  by_cases heq : own = g (a + q)
  · have hshortHere := hshort (g (a + q - 1)) (!(g (a + q + 1)))
    rw [heq] at hshortHere
    exact lt_asymm hcross.2 hshortHere
  · have hopposite : g (a + q) = !own := by
      cases own <;> cases hbit : g (a + q)
      · exact False.elim (heq hbit.symm)
      · rfl
      · rfl
      · exact False.elim (heq hbit.symm)
    have hlongHere := hlong (g (a + q - 1)) (g (a + q + 1))
    rw [← hopposite] at hlongHere
    exact (not_le_of_gt hlongHere) hcross.1

/-- If only marginal labels can be absent from a supplied common family,
every proper interior label of the scan belongs to that family. -/
theorem rank_certification_scan_interior_mem_common {K : ℕ} (f : Fin K → Fin N)
    (hmarginal : ∀ i : Fin N, (∀ j, f j ≠ i) → ∃ l q, cost i l false q < 78)
    (q : ℕ) (hq : 1 ≤ q) (hqt : q < t)
    (hlow : 140 ≤ threshold q) (hhigh : threshold q ≤ (n : ℚ) - 169) :
    ∃ j, f j = ⟨a + q, by have := hScan.end_bound; omega⟩ := by
  by_contra hnone
  obtain ⟨l, right, hsmall⟩ := hmarginal
    ⟨a + q, by have := hScan.end_bound; omega⟩ (fun j heq => hnone ⟨j, heq⟩)
  exact (not_lt_of_ge (rank_certification_scan_interior_not_marginal
    hTables hScan q hq hqt hlow hhigh l false right)) hsmall

/-- In a low certification scan, every processed label belongs to the
common family. A marginal terminal label can only use its original side,
so it is absent from the processing mask. -/
theorem rank_certification_low_scan_mask_mem_common {K : ℕ} (f : Fin K → Fin N)
    (hmarginal : ∀ i : Fin N, (∀ j, f j ≠ i) → ∃ l q, cost i l false q < 78)
    (hstart : ∃ j, f j = ⟨a, by have := hScan.end_bound; omega⟩)
    (hlow : ∀ q, 140 ≤ threshold q) (hhigh : ∀ q, threshold q ≤ (n : ℚ) - 169)
    (hterminalLow : ((signedOcc mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
      (lengths ⟨a + t, hScan.end_bound⟩ : ℚ) ≤ threshold t) :
    ∀ i ∈ mask, ∃ j, f j = i := by
  intro i hi
  have hbit : g i.val = true := by
    rw [hScan.mask_eq] at hi
    exact (Finset.mem_filter.mp hi).2
  have hbefore : a ≤ i.val := by
    by_contra hnot
    have hfalse := hScan.before i.val (by omega)
    rw [hbit] at hfalse
    contradiction
  have hafter : i.val ≤ a + t := by
    by_contra hnot
    have hfalse := hScan.after i.val (by omega)
    rw [hbit] at hfalse
    contradiction
  by_cases hfirst : i.val = a
  · obtain ⟨j, hj⟩ := hstart
    exact ⟨j, hj.trans (Fin.ext hfirst.symm)⟩
  by_cases hlast : i.val = a + t
  · by_contra hnone
    obtain ⟨l, right, hsmall⟩ := hmarginal i (fun j heq => hnone ⟨j, heq⟩)
    have hlong := (rank_certification_marginal_side_threshold_bounds hTables
      i l false right hsmall (threshold t) (hlow t) (hhigh t)).2
    have hcurrent := rank_certification_measure_of_choice hTables g i
    rw [← hScan.mask_eq, hbit] at hcurrent
    have heq : (⟨a + t, hScan.end_bound⟩ : Fin N) = i := Fin.ext hlast.symm
    rw [heq, hcurrent] at hterminalLow
    exact (not_le_of_gt (hlong (g (i.val - 1)) (g (i.val + 1)))) hterminalLow
  · obtain ⟨j, hj⟩ := rank_certification_scan_interior_mem_common hTables hScan f hmarginal
      (i.val - a) (by omega) (by omega) (hlow _) (hhigh _)
    exact ⟨j, hj.trans (Fin.ext (by change a + (i.val - a) = i.val; omega))⟩

end

end BurnsideX.Proof
