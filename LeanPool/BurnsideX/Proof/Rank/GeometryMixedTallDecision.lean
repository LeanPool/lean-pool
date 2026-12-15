/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryMixedTallProfiles

/-! # Canonical-context comparison for tall labels in a mixed periodic word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: a label above the small-side cutoff inherits its actual left
and right certification contexts and physical winner decision from one
canonical end window. Both minima and the positioned tie cuts must be
transported; a scalar row comparison alone is insufficient. -/
theorem rank_mixed_period_tall_label_choice_false (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 154) A)
    (hnormal : RankNormalizationHypotheses m n s)
    (a L₁ R₁ L₂ R₂ : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hred₁ : FreeGroup.IsReduced (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord))
    (hred₂ : FreeGroup.IsReduced (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord))
    (hcan₁ : L₁ * a ^ 15 * R₁ ∈ canonicalWords n s)
    (hcan₂ : L₂ * a ^ 15 * R₂ ∈ canonicalWords n s)
    (hAword : A = L₁ * a ^ Npow * R₂)
    (hred : FreeGroup.IsReduced (L₁.toWord ++ (List.replicate Npow a.toWord).flatten ++ R₂.toWord))
    (N : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (j : Fin N) (htall : (n : ℚ) / 2 - 77 < cost j false false false) :
    choice j.val = false := by
  let c := fun own : Bool => cost j (minimum j own).1 own (minimum j own).2
  have hprofile := rank_mixed_period_tall_original_minimum_le
      m n hm hn hbound s hs triangles hprev A hA hsmall hnormal
      a L₁ R₁ L₂ R₂ Npow hNpow ha hnot hred₁ hred₂ hcan₁ hcan₂ hAword hred
      N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice hRun j htall
  apply bool_winner_agreement_of_matching_profiles c c (choice j.val) false
    (fun _ => rfl) (hRun.winner j) hprofile
  intro htie
  obtain ⟨removedLeft, removedRight, capLeft, capRight, middle,
    cycles, Iu, Iv, Fu, Fv, shifted, u₀, v₀, c₀, d, p, d₁, d₂, d₃, e, tail,
    hdiagram, hremovedLeft, hremovedRight, hleft, hraw, hbody, hlong,
    hremovedLeftShort, hremovedRightShort, hcapLeftShort, hcapRightShort,
    hIu, hIv, hframe, hkeys⟩ := hRun.tie j htie
  obtain ⟨key, hleast, hchoice⟩ := hkeys
  have hmem := rank_mixed_period_tall_tied_key_mem_original
      m n hm hn hbound s hs triangles hprev A hA hsmall hnormal
      a L₁ R₁ L₂ R₂ Npow hNpow ha hnot hred₁ hred₂ hcan₁ hcan₂ hAword hred
      N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice hRun j htall htie
      removedLeft removedRight capLeft capRight middle cycles Iu Iv Fu Fv shifted
      u₀ v₀ c₀ d p d₁ d₂ d₃ e tail
      ⟨hdiagram, hremovedLeft, hremovedRight, hleft, hraw, hbody, hlong,
        hremovedLeftShort, hremovedRightShort, hcapLeftShort, hcapRightShort,
        hIu, hIv, hframe⟩ key hleast
  exact hchoice.mpr hmem

end BurnsideX.Proof
