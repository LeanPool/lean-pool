/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerStability
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedSeamUniqueness
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedCenteredMaskChain

/-! # Canonical agreement for the same actual prepared-product winner

The selected preparation history is retained. Its unique possibly oversized
original marked row allows a centered actual turn path, all of whose words
stay in the winner stability domain.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART

/-- Actual bounded transport to the same winning word proves canonical
agreement without imposing the generic 31-period source margin. -/
theorem rankCanonicalForm_eq_winner_output_of_actual_mu_path_succ
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hlaws : RankWinnerOutputHypotheses m n (r + 1) (IsRankWinnerOutput n (r + 1)))
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (C W : FreeGroup (Fin m)) (hC : C ∈ canonicalWords n r)
    (hmu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C)
    (hwinner : IsRankWinnerOutput n (r + 1) C W)
    (hpath : Relation.ReflTransGen (fun X Y =>
      (X ∈ canonicalWords n r ∧ ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) X) ∧
      (Y ∈ canonicalWords n r ∧ ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) Y) ∧
        IsRankTurnAtLeast n (r + 1) 15 X Y) C W) :
    rankCanonicalForm n (r + 1) C = W := by
  have hCprev : C ∈ canonicalWords n ((r + 1) - 1) := by
    simpa only [Nat.add_sub_cancel] using hC
  obtain ⟨hWprev, hWsmall, hCoset⟩ :=
    hlaws.output_properties C W hCprev hmu hwinner
  have hBand : (n : ℚ) / 2 + 46 ≤ (n : ℚ) - 123 :=
    auxiliary_half_add_le_sub (a := 46) (b := 123)
      ((Nat.le_add_right 338 153).trans hbound)
  have hWmu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) W :=
    fun hlarge => hWsmall (hlarge.mono_threshold hBand)
  obtain ⟨Z, hWZ⟩ := hlaws.exists_output W hWprev hWmu
  have hWZeq := rank_winner_output_eq_of_mu_chain_succ m n hm hn hbound r hr
    triangles hprev hlaws C W W Z hC hmu hpath hwinner hWZ
  have hZcan : Z ∈ canonicalWords n (r + 1) :=
    (canonicalWords_succ_iff_winner_output n (r + 1) (Nat.succ_le_succ hr) Z).mpr
      ⟨W, hWprev, hWsmall, hWZ⟩
  have hWcan : W ∈ canonicalWords n (r + 1) := hWZeq.symm ▸ hZcan
  exact ((hnormal.classify C W).mpr hCoset.symm).trans (hnormal.fixed W hWcan)


/-- The actual prepared product and its actual selected winner agree with
canonicalization, using the prepared seam's unique oversized original row.
No stronger global bound is imposed on the prepared word. -/
theorem rankCanonicalForm_eq_winner_output_of_prepared_product_succ
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hlaws : RankWinnerOutputHypotheses m n (r + 1) (IsRankWinnerOutput n (r + 1)))
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (A B p₀ q₀ X C L Q R U V W : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hprepared : RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hwinner : IsRankWinnerOutput n (r + 1) C W) :
    rankCanonicalForm n (r + 1) C = W := by
  classical
  have hprev' : ∀ i, i ≤ (r + 1) - 1 → RankConstructionHypotheses m n i triangles := by
    simpa only [Nat.add_sub_cancel] using hprev
  have hcores : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev' i hi).toRankCoreHypotheses
  obtain ⟨hC, hmu, N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft,
    signedRight, sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight,
    minimum, corners, choice, hRun, hW⟩ := (isRankWinnerOutput_iff n (r + 1) C W).mp hwinner
  let T := Finset.univ.filter (fun j : Fin N => choice j.val = true)
  change W = words T at hW
  have hStage (j : Fin N) : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by
    simp only [Finset.sdiff_empty, Finset.mem_univ]
  have hOriginalRow (j : Fin N) :
      ((familyOcc ∅ j).2.1.length : ℚ) / lengths j = cost j false false false := by
    have hRow := rank_certification_measure_of_mask hRun.tables ∅ j false false false
      (by simp only [Finset.notMem_empty, Bool.false_eq_true])
      (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
      (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
    rw [((hRun.signed.side ∅ j).unprocessed (Finset.notMem_empty j)).1] at hRow
    exact hRow
  have hLarge (j : Fin N) (hj : (n : ℚ) - 169 < cost j false false false) :
      ((n : ℚ) - 169) * (familyRoots ∅ j).toWord.length <
        ((familyOcc ∅ j).2.1.length : ℚ) := by
    rw [(hRun.family.stage ∅).period_length j (hStage j)]
    apply (lt_div_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos j))).mp
    rwa [hOriginalRow]
  have hMaxSource (j : Fin N) : IsMaximalRankOccurrence n (r + 1) C
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 := by
    simpa only [hRun.family.source] using (hRun.family.stage ∅).maximal j (hStage j)
  have hUniqueLarge (i j : Fin N)
      (hi : (n : ℚ) - 169 < cost i false false false)
      (hj : (n : ℚ) - 169 < cost j false false false) : i = j := by
    obtain ⟨I, hI⟩ := (hRun.family.stage ∅).fractional i (hStage i)
    obtain ⟨J, hJ⟩ := (hRun.family.stage ∅).fractional j (hStage j)
    have hEq := hprepared.large_marks_eq hm hn hbound (Nat.succ_le_succ hr) hprev' hA hB
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
      (hMaxSource i) (hMaxSource j) (familyRoots ∅ i) (familyRoots ∅ j)
      ((hRun.family.stage ∅).relator i (hStage i)) ((hRun.family.stage ∅).relator j (hStage j))
      I J hI hJ (hLarge i hi) (hLarge j hj)
    exact hRun.family.ordered.injective (congrArg List.length hEq.1)
  have hSource : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) (words ∅) := by
    rw [hRun.family.source]
    exact hmu
  have hTarget : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) (words T) := by
    rw [← hW]
    exact (hlaws.output_properties C W hC hmu hwinner).2.1
  have hE : ∀ i j : Fin N, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔
      i ⋖ j ∨ j ⋖ i := by
    intro i j
    simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  have hpath := rank_signed_mask_mu_chain_of_unique_large hRun.family hRun.signed hRun.tables
    hm hn hbound (Nat.succ_pos r) hcores hE T hSource hTarget hUniqueLarge
  rw [hRun.family.source, ← hW] at hpath
  apply rankCanonicalForm_eq_winner_output_of_actual_mu_path_succ m n hm hn hbound r hr
    triangles hprev hlaws hnormal C W
  · simpa only [Nat.add_sub_cancel] using hC
  · exact hmu
  · exact hwinner
  · simpa only [Nat.add_sub_cancel] using hpath

end BurnsideX.Proof
