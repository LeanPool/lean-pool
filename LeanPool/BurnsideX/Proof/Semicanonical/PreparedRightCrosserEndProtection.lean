/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRun
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationGuardedPrefixCubes
public import LeanPool.BurnsideX.Proof.Turns.CommonPrefixEndProtection

/-! # The original right crosser reaches the retained prepared boundary

The left-only corner keeps its right context, so its endpoint crosses
the new position of the SAME source suffix. The later right labels keep
its START. Maximality then prevents its endpoint from retreating strictly
inside the retained prefix, including when the remaining trace is short.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s Ns : ℕ} {C : FreeGroup (Fin m)}
    {lengths : Fin Ns → ℕ}
    {cores : Fin Ns → List (Fin m × Bool)} {coreRoots : Fin Ns → FreeGroup (Fin m)}
    {words : Finset (Fin Ns) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideCores : Fin Ns → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)}
    {cost : Fin Ns → Bool → Bool → Bool → ℚ}
    {interacts : Fin Ns → Fin Ns → Prop}
    {allowedLeft allowedRight : Fin Ns → Bool → Prop}
    {minimum : Fin Ns → Bool → Bool × Bool}
    {corners : Fin Ns → Bool → Finset (Fin Ns)} {choice : ℕ → Bool}
    (hRun : RankWinnerRunHypotheses m n s Ns C lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)

include hRun in
theorem rank_original_right_crosser_reaches_retained_prefix_at_winner_mask
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (base T : Finset (Fin Ns)) (k : Fin Ns) (hBase : base ⊆ T)
    (hLeft : ∀ j ∈ base, j < k)
    (hRight : ∀ j ∈ T, j ∉ base → k < j)
    (oldPrefix newPrefix tail : List (Fin m × Bool))
    (hSource : C.toWord = oldPrefix ++ tail)
    (hBaseWord : (words base).toWord = newPrefix ++ tail)
    (hRetained : newPrefix <+: (words T).toWord)
    (hCross : oldPrefix.length ≤
      (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length) :
    newPrefix.length ≤ (signedOcc T k).1.length + (signedOcc T k).2.1.length := by
  classical
  have hR := (hRun.signed.right_context_and_cap_eq_empty_of_left_mask k base hLeft).1
  have hOld := ((hRun.signed.side ∅ k).unprocessed (Finset.notMem_empty k)).1
  have hOldWord := congrArg List.length
    (((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hRun.signed.side ∅ k).maximal).2.1)
  have hBaseLength := congrArg List.length
    (((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hRun.signed.side base k).maximal).2.1)
  rw [hOld, hRun.family.source, hSource] at hOldWord
  rw [hBaseWord, hR, hOld] at hBaseLength
  simp only [List.length_append] at hOldWord hBaseLength
  have hBaseCross : newPrefix.length ≤
      (signedOcc base k).1.length + (signedOcc base k).2.1.length := by omega
  let value := fun U : Finset (Fin Ns) => (signedOcc U k).1
  have hFace (U : Finset (Fin Ns)) (_hU : U ⊆ T) (j : Fin Ns)
      (hj : j ∈ T \ U) (hRemove : ¬(¬k < j)) : value (insert j U) = value U := by
    have hkj : k < j := by simpa only [not_not] using hRemove
    exact ((hRun.signed.face U j (Finset.mem_sdiff.mp hj).2 k (ne_of_lt hkj)).before_context hkj).1
  have hFilter : T.filter (fun j => ¬k < j) = base := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, hKeep⟩
      by_cases hjBase : j ∈ base
      · exact hjBase
      · exact False.elim (hKeep (hRight j hj hjBase))
    · intro hj
      exact ⟨hBase hj, fun h => (not_lt_of_ge (hLeft j hj).le) h⟩
  have hStart : (signedOcc T k).1 = (signedOcc base k).1 := by
    have h := finite_subset_locality (fun j : Fin Ns => ¬k < j) T value hFace
      T (Finset.Subset.refl _)
    simpa only [hFilter, value] using h
  obtain ⟨targetTail, hTargetTail⟩ := hRetained
  exact (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hRun.signed.side base
      k).maximal).end_not_before_common_prefix
    hm hn hbound hprev (words base) (words T) newPrefix tail targetTail
    (signedOcc base k).1 (signedOcc base k).2.1 (signedOcc base k).2.2
    (signedOcc T k).1 (signedOcc T k).2.1 (signedOcc T k).2.2
    hBaseWord hTargetTail.symm (hRun.signed.side T k).maximal
    (congrArg List.length hStart.symm) hBaseCross

end

end BurnsideX.Proof
