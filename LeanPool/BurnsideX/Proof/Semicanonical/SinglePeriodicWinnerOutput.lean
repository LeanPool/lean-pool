/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SinglePeriodicFamily
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRun
public import LeanPool.BurnsideX.Proof.Turns.FreeCapPeriodicPhase
public import LeanPool.BurnsideX.Proof.Turns.PhasedPrefixComplement

/-! # An actual one-label winner chooses the original or phased complementary side -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual complete run has at most one label. If its selected mask
is nonempty, its sole face is the old-normalized inverse complement fixed
by the retained phase. No minimizing policy or physical tie is discarded:
either actual bit is permitted and leads to one of these two words. -/
theorem rank_winner_output_eq_source_or_phased_complement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (A B U V R D P E a Y : FreeGroup (Fin m))
    (hA : A = rankCanonicalForm n (s - 1) U)
    (hR : R.toWord = U.toWord ++ V.toWord)
    (hword : A.toWord = D.toWord ++ P.toWord ++ E.toWord)
    (hD : IsPowerFreeModulo n (s - 1) 15 D)
    (hE : IsPowerFreeModulo n (s - 1) 15 E)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hP : P.toWord <:+: (List.replicate K a.toWord).flatten)
    (tail : List (Fin m × Bool))
    (htrace : A.toWord = Y.toWord ++ (List.replicate 16 a.toWord).flatten ++ tail)
    (hphase : QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j))
        (Y * a ^ n * Y⁻¹) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j)) R)
    (houtput : IsRankWinnerOutput n s A B) :
    B = A ∨ B = (rankCanonicalForm n (s - 1) V)⁻¹ := by
  classical
  obtain ⟨_, _, N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, hRun, hBword⟩ :=
    (isRankWinnerOutput_iff n s A B).mp houtput
  have hN := hRun.family.card_le_one_of_periodic_middle hm hn hbound (by omega)
    hprev D P E a hword hD hE ha K hP
  let mask := Finset.univ.filter (fun j : Fin N => choice j.val = true)
  by_cases hempty : mask = ∅
  · left
    change B = words mask at hBword
    rw [hBword, hempty, hRun.family.source]
  right
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hmask : mask = {j} := by
    ext k
    simp only [Finset.mem_singleton]
    constructor
    · intro _
      apply Fin.ext
      have hk := k.isLt
      have hj' := j.isLt
      omega
    · intro hkj
      rw [hkj]
      exact hj
  have hjactive : j ∈ (Finset.univ : Finset (Fin N)) \ ∅ := by
    simp only [Finset.sdiff_empty, Finset.mem_univ]
  have hstage := hRun.family.stage ∅
  obtain ⟨J, hperiod⟩ := hstage.fractional j hjactive
  have hmax := hstage.maximal j hjactive
  rw [hRun.family.source] at hmax
  have hrel := hstage.relator j hjactive
  have hlong : 78 * (familyRoots ∅ j).toWord.length ≤ (familyOcc ∅ j).2.1.length := by
    rw [hstage.period_length j hjactive]
    exact (hRun.family.original_bounds j).1
  have hphaseGroup := long_occurrence_phase_eq_of_sixteen_period_trace m n hm hn hbound s
    (by omega) hprev A D P E a hword hD hE ha K hP
      Y.toWord (List.replicate 16 a.toWord).flatten tail htrace 16 List.prefix_rfl
        (by rw [PowerRemainder.length_flatten_replicate])
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
        (familyRoots ∅ j) J hmax hrel hperiod hlong
  have hphaseMark :
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ s - 1, relators n q))
          (FreeGroup.mk (familyOcc ∅ j).1 * familyRoots ∅ j ^ n *
            (FreeGroup.mk (familyOcc ∅ j).1)⁻¹) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ s - 1, relators n q)) R := by
    rw [hphaseGroup]
    simpa only [FreeGroup.mk_toWord] using hphase
  have hface := (hRun.family.face ∅ j hjactive).2.1
  change B = words mask at hBword
  calc
    B = words {j} := by rw [hBword, hmask]
    _ = _ := by
      rw [show ({j} : Finset (Fin N)) = insert j ∅ by simp only [Finset.insert_empty], hface]
      exact rankCanonicalForm_phased_prefix_complement (hprev (s - 1) le_rfl)
        A U V R (familyRoots ∅ j) hA hR
          (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
            ((isMaximalRankOccurrence_iff n s A _ _ _).mp hmax).2.1 hphaseMark

end BurnsideX.Proof
