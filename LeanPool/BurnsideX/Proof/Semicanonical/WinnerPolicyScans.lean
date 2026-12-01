/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationNoncertifiedSide
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationRightColumnOrientation

/-! # Favorable sides have scans through essential edges

The actual finite scan can continue across an edge only if that edge changes
the current measure row. Thus a proved noninteraction row law prevents the
full-cover scan from crossing an irrelevant edge.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A favorable side of an essential right neighbour has an actual low
scan, all of whose traversed edges are essential. The row-independence
premise is separate from the finite scan construction. -/
theorem exists_rank_favorable_essential_right_scan
    {m n s N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words
      familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (sequence : ℕ → Bool) (hfirst : sequence 1 = true) (interacts : Fin N → Fin N → Prop)
    (hrows : ∀ i k, i ⋖ k → ¬interacts i k → ∀ l own q,
      cost i l own q = cost i l own false)
    (j i : Fin N) (hji : j ⋖ i) (hessential : interacts j i)
    (own : Bool)
    (hfavorable : ∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') :
    ∃ (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
      (hscan : RankCertificationScanWordHypotheses m n s N lengths words signedOcc signedRoots
        j.val t ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0)
        g mask W),
      (∀ k l : Fin N, k ⋖ l → j.val ≤ k.val → l.val ≤ j.val + t → interacts k l) ∧
      ((signedOcc mask ⟨j.val + t, hscan.end_bound⟩).2.1.length : ℚ) /
        (lengths ⟨j.val + t, hscan.end_bound⟩ : ℚ) ≤
          ((n / 2 : ℕ) : ℚ) + 46 + if sequence t then 31 else 0 := by
  have hjiVal := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hji)
  have ha : j.val + 1 < N := by have := i.isLt; omega
  obtain ⟨t, g, mask, W, hscan⟩ := exists_rank_certification_scan_word hSigned hTables
    j.val ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0)
  refine ⟨ha, t, g, mask, W, hscan, ?_, ?_⟩
  · intro k l hkl hjk hlt
    have hklVal := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hkl)
    by_cases hkj : k.val = j.val
    · have hkj' : k = j := Fin.ext hkj
      have hli : l = i := Fin.ext (by omega)
      simpa only [hkj', hli] using hessential
    · by_contra hnot
      let q := k.val - j.val
      have hq : 1 ≤ q := by dsimp only [q]; omega
      have hqt : q < t := by dsimp only [q]; omega
      have hk : (⟨j.val + q, by omega⟩ : Fin N) = k := Fin.ext (by dsimp only [q]; omega)
      have hl : (⟨j.val + q + 1, by omega⟩ : Fin N) = l :=
        Fin.ext (by dsimp only [q]; omega)
      have hcross := hscan.rows q hq hqt
      dsimp only at hcross
      rw [hk, hl] at hcross
      have hcurrent := rank_certification_measure_of_choice hTables g k
      have hnext := rank_certification_measure_after_next_choice_toggle hTables g k l hklVal.symm
      rw [← hscan.mask_eq] at hcurrent hnext
      rw [hcurrent, hnext] at hcross
      have heq : cost k (g (k.val - 1)) (g k.val) (g (k.val + 1)) =
          cost k (g (k.val - 1)) (g k.val) (!(g (k.val + 1))) :=
        (hrows k l hkl hnot _ _ _).trans (hrows k l hkl hnot _ _ _).symm
      exact (not_lt_of_ge hcross.1) (heq.symm ▸ hcross.2)
  · obtain ⟨l, q, l', q', hcomparison⟩ := hfavorable
    by_contra! hhigh
    have hdom := high_scan_side_uniformly_dominates hSigned hTables hscan
      (integral_scan_first_floor hfirst) hhigh l q l' q'
    have hi : (⟨j.val + 1, ha⟩ : Fin N) = i := Fin.ext hjiVal
    exact (not_lt_of_ge hcomparison) (by simpa only [hi] using hdom)

end BurnsideX.Proof
