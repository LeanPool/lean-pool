/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedCanonicalPrefixChains

/-! # Actual source stop owners with their original essential scans

Retain the complete source enumeration and its last whole-prefix owner.
No output re-enumeration or current-canonicality assertion is needed.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool}
    {corners : Fin N → Bool → Finset (Fin N)}
    {choice : ℕ → Bool}
    (hRun : RankWinnerRunHypotheses m n (r + 1) N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)

include hRun in
theorem exists_rank_prepared_source_last_whole_prefix_owner_and_scan
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r → RankConstructionHypotheses m n k triangles)
    (H : FreeGroup (Fin m)) (hCanonical : H ∈ canonicalWords n (r + 1))
    (common oldTail newTail : List (Fin m × Bool))
    (hSourceWord : A.toWord = common ++ oldTail)
    (hInputWord : H.toWord = common ++ newTail)
    (first : Fin N) (hProcessed : choice first.val = true) :
    (∀ k : Fin N, common.length < (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length) ∨
      ∃ owner : Fin N,
        (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length ≤ common.length ∧
        (∀ k : Fin N,
          (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ common.length → k ≤ owner) ∧
        (owner ≤ first ∨
          ∃ (own : Bool) (hStart : first.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
            (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
          ∃ hScan : RankCertificationScanWordHypotheses m n (r + 1) N lengths words signedOcc
              signedRoots
            first.val t hStart own
            (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
            g mask W,
            (∀ i k : Fin N, i ⋖ k → first.val ≤ i.val → k.val ≤ first.val + t → interacts i k) ∧
            owner.val ≤ first.val + t ∧
            ∀ (q : ℕ) (_hq : 1 ≤ q) (hqt : q < t) (T : Finset (Fin N)),
              78 * (signedRoots T ⟨first.val + q, by
                have := hScan.end_bound
                omega⟩).toWord.length ≤
                (signedOcc T ⟨first.val + q, by have := hScan.end_bound; omega⟩).2.1.length) := by
  classical
  let whole := Finset.univ.filter (fun k : Fin N =>
    (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ common.length)
  by_cases hWhole : whole.Nonempty
  · let owner := whole.max' hWhole
    have hOwnerWhole := (Finset.mem_filter.mp (Finset.max'_mem whole hWhole)).2
    have hOwnerLast (k : Fin N)
        (hk : (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ common.length) : k ≤ owner :=
      Finset.le_max' whole k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    refine Or.inr ⟨owner, hOwnerWhole, hOwnerLast, ?_⟩
    by_cases hBefore : owner ≤ first
    · exact Or.inl hBefore
    · have hEarlier : first < owner := lt_of_not_ge hBefore
      have hReplay := canonical_word_has_winner_self_replay m n hm hn hbound r hr
        triangles hprev H hCanonical
      obtain ⟨_, _, M, ls, cs, crs, ws, fs, frs, fls, frrs, ss, srs,
          os, ors, ols, orrs, scs, scrs, costs, edges, als, ars, mins, cns, bits, hOtherRun, _⟩ :=
        (isRankWinnerOutput_iff n (r + 1) H H).mp hReplay
      have hKN : owner.val + 1 ≤ N := by have := owner.isLt; omega
      have hOwner : Fin.castLE hKN (Fin.last owner.val) = owner := Fin.ext rfl
      have hActive : owner ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
      have hLong : 78 * (familyRoots ∅ owner).toWord.length ≤ (familyOcc ∅ owner).2.1.length := by
        simpa only [(hRun.family.stage ∅).period_length owner hActive] using
          (hRun.family.original_bounds owner).1
      let start : Fin owner.val := ⟨first.val, hEarlier⟩
      obtain ⟨_, own, hStart, t, g, mask, W, hScan, hEssential, hReached, hProper⟩ :=
        exists_rank_prepared_source_scan_at_long_common_prefix_trace
          (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
          (hr := hr) (hprev := hprev) (hCanonical := hCanonical) (hKN := hKN)
          (common := common) (oldTail := oldTail) (newTail := newTail)
          (hA := hSourceWord) (hB := hInputWord)
          (trace := (familyOcc ∅ owner).2.1)
          (hTrace := by simpa only [hOwner] using (List.prefix_refl (familyOcc ∅ owner).2.1))
          (hLong := by simpa only [hOwner] using hLong)
          (hFits := by simpa only [hOwner] using hOwnerWhole)
          (j := start) (hProcessed := hProcessed)
      apply Or.inr
      refine ⟨own, hStart, t, g, mask, W, hScan, hEssential, ?_, hProper⟩
      dsimp only [start] at hReached
      omega
  · apply Or.inl
    intro k
    by_contra hNot
    exact hWhole ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩

end

end BurnsideX.Proof
