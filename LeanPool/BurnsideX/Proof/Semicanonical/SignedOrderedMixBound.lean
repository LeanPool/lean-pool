/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SignedMaskLocality
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerMaskBound
public import LeanPool.BurnsideX.ART.Word.OrderedMaskCorners

/-! # The actual semicanonical bound along an ordered two-mask interpolation -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
  {E : Fin N → Fin N → Prop} [DecidableRel E] {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight :
    Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hCert hSigned

/-- At each ordered interpolation point, every side agrees locally with
an endpoint or differs from it by one other-label flip. Thus the WHOLE word
stays within kappa+31, using complete long-occurrence coverage. -/
theorem not_hasLargeRankPower_ordered_signed_mask_mix
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (κ : ℚ) (hκ : 109 ≤ κ) (S T M : Finset (Fin N)) (cut : ℕ)
    (hM : ∀ k : Fin N, k ∈ M ↔ if k.val < cut then k ∈ T else k ∈ S)
    (hS : ¬HasLargeRankPower n r κ (words S))
    (hT : ¬HasLargeRankPower n r κ (words T)) :
    ¬HasLargeRankPower n r (κ + 31) (words M) := by
  apply not_hasLargeRankPower_of_signed_bounds hCert hSigned hm hn hbound hr hprev
    M (κ + 31) (by linarith only [hκ])
  intro j
  obtain ⟨V, U, hV, hchange, hown, hneighbours⟩ :=
    exists_one_neighbour_corner_of_ordered_mix S T M cut hM j
  have hsmallV : ¬HasLargeRankPower n r κ (words V) := by
    rcases hV with rfl | rfl
    · exact hS
    · exact hT
  have hword : (signedOcc M j).2.1 = (signedOcc U j).2.1 :=
    rank_signed_side_word_eq_of_matching_local_bits hSigned hE M U j hown
      (fun k hk => hneighbours k ((hE j k).mp hk))
  obtain ⟨J, hperiod⟩ := (hSigned.side V j).fractional
  have hboundV : ((signedOcc V j).2.1.length : ℚ) ≤ κ * (lengths j : ℚ) := by
    have h := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hSigned.side V
        j).maximal).length_le_of_not_hasLargeRankPower
      n r (by omega) hr κ (words V) (signedOcc V j).1 (signedOcc V j).2.1
      (signedOcc V j).2.2 (signedRoots V j) (hSigned.side V j).relator J hperiod hsmallV
    simpa only [(hSigned.side V j).period_length] using h
  rcases hchange with rfl | ⟨i, hji, rfl⟩
  · rw [hword]
    exact hboundV.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0 : ℚ) ≤ 31))
      (Nat.cast_nonneg _))
  · rw [hword]
    have hchange := (rank_signed_side_toggle_length_bounds hSigned V i j hji).2
    have hchangeQ :
        ((signedOcc (if i ∈ V then V.erase i else insert i V) j).2.1.length : ℚ) <
          ((signedOcc V j).2.1.length : ℚ) + 31 * (lengths j : ℚ) := by
      exact_mod_cast hchange
    have htotal :
        ((signedOcc (if i ∈ V then V.erase i else insert i V) j).2.1.length : ℚ) <
          (κ + 31) * (lengths j : ℚ) := by
      rw [add_mul]
      exact hchangeQ.trans_le (add_le_add hboundV le_rfl)
    exact htotal.le

end

end BurnsideX.Proof
