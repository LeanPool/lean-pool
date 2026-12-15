/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.ART.Turns.FiniteLocality

/-! # Literal full-body gaps depend only on their two adjacent labels

Extracted without changing its proof from the checked rank-two perimeter
module: both statements already quantify over every rank. A face before
the pair fixes the two right contexts and the later body; a face after
the pair fixes the two prefixes and the earlier body. Cancelling the
actual maximal-occurrence words preserves the same literal gap.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_signed_body_gap_iff_of_external_face
    {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hGraph : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (T : Finset (Fin N)) (i j k : Fin N) (hij : i ⋖ j) (hk : k ∉ T)
    (hki : k ≠ i) (hkj : k ≠ j) (G : List (Fin m × Bool)) :
    ((signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G ↔
      (signedOcc (insert k T) j).1 = (signedOcc (insert k T) i).1 ++
        (signedOcc (insert k T) i).2.1 ++ G) := by
  have hTailGap (U : Finset (Fin N)) :
      (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ G ↔
        (signedOcc U i).2.2 = G ++ (signedOcc U j).2.1 ++ (signedOcc U j).2.2 := by
    have hWordI := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (hSigned.side U i).maximal).2.1
    have hWordJ := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (hSigned.side U j).maximal).2.1
    constructor
    · intro hGap
      apply List.append_cancel_left (as := (signedOcc U i).1 ++ (signedOcc U i).2.1)
      simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
    · intro hGap
      apply List.append_cancel_right (bs := (signedOcc U j).2.1 ++ (signedOcc U j).2.2)
      simpa only [hGap, List.append_assoc] using hWordJ.symm.trans hWordI
  rcases lt_or_gt_of_ne hki with hki | hik
  · have hNonedge : ¬E k j := by
      intro hEdge
      rcases (hGraph k j).mp hEdge with hkjCover | hjkCover
      · exact (ne_of_lt hki) (hkjCover.unique_left hij)
      · exact lt_asymm (lt_trans hki hij.lt) hjkCover.lt
    have hFaceI := hSigned.face T k hk i (ne_of_gt hki)
    have hFaceJ := hSigned.face T k hk j (ne_of_gt (lt_trans hki hij.lt))
    have hRightI := (hFaceI.after_context hki).1
    have hRightJ := (hFaceJ.after_context (lt_trans hki hij.lt)).1
    have hBodyJ := (hFaceJ.noninteracting hNonedge).1
    rw [hTailGap T, hTailGap (insert k T), hRightI, hRightJ, hBodyJ]
  · have hjk : j < k := by
      have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
      have hnotVal : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      change i.val + 1 = j.val at hstep
      change i.val < k.val at hik
      change j.val < k.val
      omega
    have hNonedge : ¬E k i := by
      intro hEdge
      rcases (hGraph k i).mp hEdge with hkiCover | hikCover
      · exact lt_asymm hik hkiCover.lt
      · exact hkj (hikCover.unique_right hij)
    have hFaceI := hSigned.face T k hk i (ne_of_lt hik)
    have hFaceJ := hSigned.face T k hk j (ne_of_lt hjk)
    rw [(hFaceI.before_context hik).1, (hFaceJ.before_context hjk).1,
      (hFaceI.noninteracting hNonedge).1]

theorem rank_signed_body_gap_iff_at_pair_mask
    {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hGraph : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (T : Finset (Fin N)) (i j : Fin N) (hij : i ⋖ j) (G : List (Fin m × Bool)) :
    ((signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G ↔
      (signedOcc (T.filter (fun k => k = i ∨ k = j)) j).1 =
        (signedOcc (T.filter (fun k => k = i ∨ k = j)) i).1 ++
          (signedOcc (T.filter (fun k => k = i ∨ k = j)) i).2.1 ++ G) := by
  classical
  have hLocal := finite_subset_locality (fun k : Fin N => k = i ∨ k = j) Finset.univ
    (fun U => (signedOcc U j).1 = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ G)
    (fun U _ k hk hnot => propext (rank_signed_body_gap_iff_of_external_face hSigned hGraph U i j
        k hij
      (Finset.mem_sdiff.mp hk).2 (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h)) G).symm)
    T (Finset.subset_univ T)
  rw [hLocal]

end BurnsideX.Proof
