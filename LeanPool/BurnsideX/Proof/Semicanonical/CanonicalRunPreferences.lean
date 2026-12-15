/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CanonicalWinnerReplay
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedFamilyFaithfulness

/-! # Individual original-side decisions on a canonical source

Equality of the actual output word is first proved by self-replay and
uniqueness. Faithfulness of the SAME signed family then excludes every
nonempty choice mask. Output equality alone is not used to identify bits.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every actual run on a canonical source keeps each of its original
labels. This proves the individual decision statement in the paper's
idempotence remark, including arbitrary admissible witness choices. -/
theorem rank_winner_run_choices_false_of_canonical_source (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n s)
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
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice) :
    ∀ j : Fin N, choice j.val = false := by
  classical
  have hsucc : s - 1 + 1 = s := by omega
  have hBB : IsRankWinnerOutput n s A A := by
    simpa only [hsucc] using canonical_word_has_winner_self_replay
      m n hm hn hbound (s - 1) (by omega) triangles hprev A
        (by simpa only [hsucc] using hA)
  have hdata := (isRankWinnerOutput_iff n s A A).mp hBB
  let T := Finset.univ.filter (fun k : Fin N => choice k.val = true)
  have houtput : IsRankWinnerOutput n s A (words T) := by
    apply (isRankWinnerOutput_iff n s A (words T)).mpr
    exact ⟨hdata.1, hdata.2.1, N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
      familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
      signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
      allowedLeft, allowedRight, minimum, corners, choice, hRun, rfl⟩
  have hsame : words T = A := by
    exact winner_output_eq_canonical_input m n hm hn hbound (s - 1) (by omega)
      triangles hprev A (words T) (by simpa only [hsucc] using hA)
        (by simpa only [hsucc] using houtput)
  intro j
  cases hc : choice j.val with
  | false => rfl
  | true =>
    have hj : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩
    have hne : T.Nonempty := ⟨j, hj⟩
    let i := T.min' hne
    have hi : i ∈ T := Finset.min'_mem T hne
    have hmin : ∀ k ∈ T, i ≤ k := fun k hk => Finset.min'_le T k hk
    exact False.elim ((rank_signed_mask_ne_source_of_first_processed hm hn hbound hs hprev
      hRun.family hRun.original_upper hRun.signed hRun.tables i T hi hmin) hsame)

end BurnsideX.Proof
