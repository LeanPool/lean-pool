/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMarginalTerminalTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationClosedTerminalTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationLocalizedPolicyChains
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanEssentialEdges
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerIrrelevantRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationHighScan

/-! # Policy agreement before a deleted marginal terminal -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section ClosedPrefixPolicy

variable {m n r N M K : ℕ}
    {E : Fin N → Fin N → Prop} {F : Fin M → Fin M → Prop}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hOtherSigned : RankCertificationSignedFamilyHypotheses m n r M F otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots otherSignedLeft
          otherSignedRight
      otherSideCores otherSideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)

include hSigned hOtherSigned hTables hOtherTables in
theorem rank_right_policies_eq_before_marginal_deleted_terminal
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (hbound : 491 ≤ n) (hKN : K ≤ N) (hKM : K ≤ M) (hGhost : K < N)
    (hMarginal : ∃ l q, cost ⟨K, hGhost⟩ l false q < 78)
    (hRows : ∀ k : Fin K, k.val + 1 < K → ∀ l own q,
      otherCost (Fin.castLE hKM k) l own q = cost (Fin.castLE hKN k) l own q)
    (hFalseRows : ∀ k : Fin K, ∀ l own,
      otherCost (Fin.castLE hKM k) l own false = cost (Fin.castLE hKN k) l own false)
    (hLastFlat : ∀ k : Fin K, k.val + 1 = K → ∀ l own q,
      otherCost (Fin.castLE hKM k) l own q = otherCost (Fin.castLE hKM k) l own false)
    (hEdges : ∀ i k : Fin K, interacts (Fin.castLE hKN i) (Fin.castLE hKN k) ↔
      otherInteracts (Fin.castLE hKM i) (Fin.castLE hKM k))
    (j : Fin K) (hNext : j.val + 1 < K) :
    ∀ bit, allowedRight (Fin.castLE hKN j) bit ↔ otherAllowedRight (Fin.castLE hKM j) bit := by
  classical
  let oldJ := Fin.castLE hKN j
  let newJ := Fin.castLE hKM j
  have ha : j.val + 1 < N := lt_of_lt_of_le hNext hKN
  have hb : j.val + 1 < M := lt_of_lt_of_le hNext hKM
  let oldNext : Fin N := ⟨j.val + 1, ha⟩
  let newNext : Fin M := ⟨j.val + 1, hb⟩
  let next : Fin K := ⟨j.val + 1, hNext⟩
  have hOldCover : oldJ ⋖ oldNext := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  have hNewCover : newJ ⋖ newNext := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  have hFirst : interacts oldJ oldNext ↔ otherInteracts newJ newNext := hEdges j next
  let threshold := fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0
  have hBandLow (q : ℕ) : 140 ≤ threshold q :=
    (rank_certification_marginal_threshold_band hbound (sequence q)).1
  have hBandHigh (q : ℕ) : threshold q ≤ (n : ℚ) - 169 :=
    (rank_certification_marginal_threshold_band hbound (sequence q)).2
  obtain ⟨ghostLeft, ghostRight, hSmall⟩ := hMarginal
  have hTransfer {own : Bool} {t : ℕ} {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
      (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        j.val t ha own threshold g mask W) :
      ∃ (t' : ℕ) (g' : ℕ → Bool) (mask' : Finset (Fin M)) (W' : FreeGroup (Fin m)),
        ∃ hNew : RankCertificationScanWordHypotheses m n r M otherLengths otherWords
            otherSignedOcc otherSignedRoots
          j.val t' hb own threshold g' mask' W',
        t' ≤ t ∧ j.val + t' < K ∧
        (((otherSignedOcc mask' ⟨j.val + t', hNew.end_bound⟩).2.1.length : ℚ) /
            (otherLengths ⟨j.val + t', hNew.end_bound⟩ : ℚ) ≤ threshold t' ↔
          ((signedOcc mask ⟨j.val + t, hScan.end_bound⟩).2.1.length : ℚ) /
            (lengths ⟨j.val + t, hScan.end_bound⟩ : ℚ) ≤ threshold t) := by
    have hStop : j.val + t ≤ K := by
      by_contra hPast
      have hNon := rank_certification_scan_interior_not_marginal hTables hScan
        (K - j.val) (by omega) (by omega) (hBandLow _) (hBandHigh _) ghostLeft false ghostRight
      have hIndex : (⟨j.val + (K - j.val), by have := hScan.end_bound; omega⟩ : Fin N) =
          ⟨K, hGhost⟩ := Fin.ext (by change j.val + (K - j.val) = K; omega)
      rw [hIndex] at hNon
      exact (not_lt_of_ge hNon) hSmall
    by_cases hInside : j.val + t < K
    · by_cases hProper : j.val + t + 1 < K
      · obtain ⟨g', mask', W', hNew, _hBits, hMeasure⟩ :=
          exists_rank_certification_scan_on_matching_row_window_of_rows hTables hOtherSigned
              hOtherTables
            j.val j.val t ha hb own threshold g mask W hScan (by omega)
            (fun q hq hqt l side right => hRows ⟨j.val + q, by omega⟩
              (by change j.val + q + 1 < K; omega) l side right)
        exact ⟨t, g', mask', W', hNew, le_rfl, hInside, by rw [hMeasure]⟩
      · obtain ⟨g', mask', W', hNew, _hBits, hMeasure⟩ :=
          exists_rank_certification_scan_on_closed_terminal_row_window hTables hOtherSigned
              hOtherTables
            j.val j.val t ha hb own threshold g mask W hScan (by omega)
            (fun q hq hqt l side right => hRows ⟨j.val + q, by omega⟩
              (by change j.val + q + 1 < K; omega) l side right)
            (hFalseRows ⟨j.val + t, hInside⟩)
            (hLastFlat ⟨j.val + t, hInside⟩ (by change j.val + t + 1 = K; omega))
        exact ⟨t, g', mask', W', hNew, le_rfl, hInside, by rw [hMeasure]⟩
    · have hAtGhost : j.val + t = K := by omega
      have ht : 2 ≤ t := by omega
      have hTerminalIndex : (⟨j.val + t, hScan.end_bound⟩ : Fin N) = ⟨K, hGhost⟩ := Fin.ext hAtGhost
      obtain ⟨hLow, hHigh⟩ := rank_certification_marginal_side_threshold_bounds hTables
        ⟨K, hGhost⟩ ghostLeft false ghostRight hSmall (threshold t) (hBandLow _) (hBandHigh _)
      obtain ⟨g', mask', W', hNew, hStatus⟩ :=
        exists_rank_certification_scan_before_marginal_terminal hTables hOtherSigned hOtherTables
          j.val j.val t ha hb own threshold g mask W hScan ht (by omega)
          (fun q hq hqt l side right => hRows ⟨j.val + q, by omega⟩
            (by change j.val + q + 1 < K; omega) l side right)
          (by
            intro l side right
            exact (hLastFlat ⟨j.val + (t - 1), by omega⟩
              (by change j.val + (t - 1) + 1 = K; omega) l side right).trans
              (hFalseRows ⟨j.val + (t - 1), by omega⟩ l side))
          (by
            intro l right
            rw [hTerminalIndex]
            exact ⟨(hLow l right).le, by simpa only [Bool.not_false] using hHigh l right⟩)
      exact ⟨t - 1, g', mask', W', hNew, by omega, by omega, hStatus⟩
  have hCopyEdges {t t' : ℕ} (hLe : t' ≤ t) (hCut : j.val + t' < K)
      (hEssential : ∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k) :
      ∀ i k : Fin M, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t' → otherInteracts i k := by
    intro i k hik hLower hUpper
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
    let i' : Fin K := ⟨i.val, by omega⟩
    let k' : Fin K := ⟨k.val, by omega⟩
    exact (hEdges i' k').mp (hEssential _ _
      (Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hStep)) hLower
        (by change k.val ≤ j.val + t; omega))
  intro own
  constructor
  · intro hAllowed
    rcases (hPolicy.right oldJ own).mp hAllowed with hNone | ⟨hFalse, hNo⟩ |
      ⟨ha', t, g, mask, W, hScan, hEssential, hLow⟩
    · exact False.elim (hNone _ hOldCover)
    · apply (hOtherPolicy.right newJ own).mpr
      refine Or.inr (Or.inl ⟨hFalse, ?_⟩)
      intro k hk hInteraction
      have hkEq := hk.unique_right hNewCover
      exact hNo oldNext hOldCover (hFirst.mpr (by simpa only [hkEq] using hInteraction))
    · obtain ⟨t', g', mask', W', hNew, hLe, hCut, hStatus⟩ := hTransfer hScan
      exact (hOtherPolicy.right newJ own).mpr (Or.inr (Or.inr
        ⟨hb, t', g', mask', W', hNew, hCopyEdges hLe hCut hEssential, hStatus.mpr hLow⟩))
  · intro hAllowed
    rcases (hOtherPolicy.right newJ own).mp hAllowed with hNone | ⟨hFalse, hNo⟩ |
      ⟨hb', t', g', mask', W', hOtherScan, hOtherEssential, hLow⟩
    · exact False.elim (hNone _ hNewCover)
    · apply (hPolicy.right oldJ own).mpr
      refine Or.inr (Or.inl ⟨hFalse, ?_⟩)
      intro k hk hInteraction
      have hkEq := hk.unique_right hOldCover
      exact hNo newNext hNewCover (hFirst.mp (by simpa only [hkEq] using hInteraction))
    · have hFirstOld : interacts oldJ oldNext := hFirst.mpr
        (hOtherEssential newJ newNext hNewCover le_rfl (by
          change j.val + 1 ≤ j.val + t'
          have := hOtherScan.end_pos
          omega))
      obtain ⟨t, g, mask, W, hScan⟩ := exists_rank_certification_scan_word
        hSigned hTables j.val ha own threshold
      have hFlat := (rank_winner_certified_irrelevant_rows hSigned hTables hPolicy).2
      have hEssential := rank_certification_scan_essential_edges_of_initial_edge hTables interacts
        (fun i k hik hNot => hFlat i (fun next hNext => by
          have hEq := hNext.unique_right hik
          simpa only [hEq] using hNot)) oldJ hScan
        (fun next hCover => by
          have hEq := hCover.unique_right hOldCover
          simpa only [hEq] using hFirstOld)
      obtain ⟨tCopy, gCopy, maskCopy, WCopy, hCopy, _hLe, _hCut, hStatus⟩ := hTransfer hScan
      have hEqual := rank_certification_scan_word_unique hOtherTables hCopy hOtherScan
      have hLowCopy : ((otherSignedOcc maskCopy ⟨j.val + tCopy, hCopy.end_bound⟩).2.1.length : ℚ) /
          (otherLengths ⟨j.val + tCopy, hCopy.end_bound⟩ : ℚ) ≤ threshold tCopy := by
        simpa only [hEqual.1, hEqual.2.2.1, newJ, Fin.val_castLE, threshold] using hLow
      exact (hPolicy.right oldJ own).mpr (Or.inr (Or.inr
        ⟨ha, t, g, mask, W, hScan, hEssential, hStatus.mp hLowCopy⟩))

end ClosedPrefixPolicy

end BurnsideX.Proof
