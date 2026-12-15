/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWindowTransport
public import LeanPool.BurnsideX.ART.Semicanonical.WinnerBoolComparison

/-! # Actual essential scans escaping a matching local policy window -/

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

include hOtherSigned hTables hOtherTables in
theorem rank_right_allowed_of_matching_prefix_with_closed_boundary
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
    (hKN : K ≤ N) (hKM : K ≤ M)
    (hRows : ∀ j : Fin K, ∀ l own q,
      otherCost (Fin.castLE hKM j) l own q = cost (Fin.castLE hKN j) l own q)
    (hEdges : ∀ i j : Fin K, interacts (Fin.castLE hKN i) (Fin.castLE hKN j) ↔
      otherInteracts (Fin.castLE hKM i) (Fin.castLE hKM j))
    (j : Fin K) (hNext : j.val + 1 < K) (own : Bool)
    (hClosed : ∀ i k : Fin N, i ⋖ k → i.val < K → K ≤ k.val → ¬interacts i k)
    (hAllowed : allowedRight (Fin.castLE hKN j) own) :
    otherAllowedRight (Fin.castLE hKM j) own := by
  classical
  have ha : j.val + 1 < N := lt_of_lt_of_le hNext hKN
  have hb : j.val + 1 < M := lt_of_lt_of_le hNext hKM
  have hOldCover : (Fin.castLE hKN j) ⋖ (⟨j.val + 1, ha⟩ : Fin N) :=
    Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  rcases (hPolicy.right (Fin.castLE hKN j) own).mp hAllowed with
      hnone | ⟨hfalse, hno⟩ | ⟨ha', t, g, mask, W, hScan, hEssential, hLow⟩
  · exact False.elim (hnone _ hOldCover)
  · apply (hOtherPolicy.right (Fin.castLE hKM j) own).mpr
    refine Or.inr (Or.inl ⟨hfalse, ?_⟩)
    intro k hjk hInteraction
    have hkval : k.val = j.val + 1 :=
      (Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hjk)).symm
    let next : Fin K := ⟨j.val + 1, hNext⟩
    have hk : k = Fin.castLE hKM next := Fin.ext hkval
    have hInteractionOld := (hEdges j next).mpr (by simpa only [hk] using hInteraction)
    have hOldNext : Fin.castLE hKN next = (⟨j.val + 1, ha⟩ : Fin N) := Fin.ext rfl
    exact hno _ hOldCover (by simpa only [hOldNext] using hInteractionOld)
  · have hCut : j.val + t < K := by
      by_contra hCross
      have hEnd := hScan.end_bound
      change j.val + t < N at hEnd
      let left : Fin N := ⟨K - 1, by omega⟩
      let right : Fin N := ⟨K, by omega⟩
      have hCover : left ⋖ right := Fin.covBy_iff.mpr
        (Nat.covBy_iff_add_one_eq.mpr (by change K - 1 + 1 = K; omega))
      exact hClosed left right hCover (by change K - 1 < K; omega) (by exact le_rfl)
        (hEssential left right hCover (by change j.val ≤ K - 1; omega) (by
          change K ≤ j.val + t
          omega))
    obtain ⟨g', mask', W', hTargetScan, _hChoices, hTerminal⟩ :=
      exists_rank_certification_scan_on_matching_row_window_of_rows hTables hOtherSigned
          hOtherTables
        j.val j.val t ha' hb own
        (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0) g mask W hScan
        (by omega)
        (fun q hq hqt l side next => by
          let k : Fin K := ⟨j.val + q, by omega⟩
          have hOldIndex : Fin.castLE hKN k = (⟨j.val + q, by omega⟩ : Fin N) := Fin.ext rfl
          have hNewIndex : Fin.castLE hKM k = (⟨j.val + q, by omega⟩ : Fin M) := Fin.ext rfl
          have h := hRows k l side next
          simpa only [hOldIndex, hNewIndex] using h)
    apply (hOtherPolicy.right (Fin.castLE hKM j) own).mpr
    refine Or.inr (Or.inr ⟨hb, t, g', mask', W', hTargetScan, ?_, hTerminal.trans_le hLow⟩)
    intro i k hik hstart hend
    change j.val ≤ i.val at hstart
    change k.val ≤ j.val + t at hend
    have hstep : i.val + 1 = k.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
    let i₀ : Fin K := ⟨i.val, by omega⟩
    let k₀ : Fin K := ⟨k.val, by omega⟩
    have hOld : interacts (Fin.castLE hKN i₀) (Fin.castLE hKN k₀) := by
      apply hEssential
      · exact Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hstep)
      · exact hstart
      · exact hend
    have hNew := (hEdges i₀ k₀).mp hOld
    simpa only [show Fin.castLE hKM i₀ = i from Fin.ext rfl,
      show Fin.castLE hKM k₀ = k from Fin.ext rfl] using hNew

end ClosedPrefixPolicy

end BurnsideX.Proof
