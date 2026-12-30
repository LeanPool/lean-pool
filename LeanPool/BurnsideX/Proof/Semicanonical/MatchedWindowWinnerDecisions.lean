/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMatchedWindows
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerLocalTiedFrameBoundaryCongruence

/-! # Winner decisions in the same actual guarded window

All signed corners and physical prefix positions come from one literal window.
The policy comparison is supplied by its actual certification stopping cuts.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (corners : Fin N → Bool → Finset (Fin N))
    (otherLengths : Fin M → ℕ)
    (otherCores : Fin M → List (Fin m × Bool)) (otherCoreRoots : Fin M → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (otherInteracts : Fin M → Fin M → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (otherMinimum : Fin M → Bool → Bool × Bool)
    (otherCorners : Fin M → Bool → Finset (Fin M))
    (choice otherChoice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n s M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (oldBase newBase : ℕ)
    (hF : ∀ i, (f i).val = oldBase + i.val)
    (hG : ∀ i, (g i).val = newBase + i.val)
    (j : Fin K) (hPrevious : 0 < j.val) (hNext : j.val + 1 < K)
    (b c : FreeGroup (Fin m))
    (H H' R R' : List (Fin m × Bool))
    (hCube : ∀ T : Finset (Fin K), ∃ middle : List (Fin m × Bool),
      (words (T.image f)).toWord = H ++ (List.replicate 15 b.toWord).flatten ++
        middle ++ (List.replicate 15 c.toWord).flatten ++ R ∧
      (otherWords (T.image g)).toWord = H' ++ (List.replicate 15 b.toWord).flatten ++
        middle ++ (List.replicate 15 c.toWord).flatten ++ R' ∧
      (∀ i, ∃ P : List (Fin m × Bool),
        (signedOcc (T.image f) (f i)).1 = H ++ P ∧
        (otherSignedOcc (T.image g) (g i)).1 = H' ++ P ∧
        (signedOcc (T.image f) (f i)).2.1 = (otherSignedOcc (T.image g) (g i)).2.1 ∧
        signedRoots (T.image f) (f i) = otherSignedRoots (T.image g) (g i)) ∧
      (∀ i, H.length < (signedOcc (T.image f) (f i)).1.length ∧
        (signedOcc (T.image f) (f i)).1.length + (signedOcc (T.image f) (f i)).2.1.length <
          H.length + ((List.replicate 15 b.toWord).flatten ++ middle ++
            (List.replicate 15 c.toWord).flatten).length) ∧
      (∀ i, H'.length < (otherSignedOcc (T.image g) (g i)).1.length ∧
        (otherSignedOcc (T.image g) (g i)).1.length + (otherSignedOcc (T.image g)
            (g i)).2.1.length <
          H'.length + ((List.replicate 15 b.toWord).flatten ++ middle ++
            (List.replicate 15 c.toWord).flatten).length))
    (hAllowed : ∀ bit, (allowedLeft (f j) bit ↔ otherAllowedLeft (g j) bit) ∧
      (allowedRight (f j) bit ↔ otherAllowedRight (g j) bit))

include m n hm hn hbound s hs triangles hprev A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hRun
    hOtherRun f g oldBase newBase hF hG j hPrevious hNext b c H H' R R' hCube hAllowed in
/-- Actual complete signed windows and their two policies determine the same
winner bit. The tied case uses the actual singleton diagrams and their common
middle to identify cap displacement; no equality of selected cores is used. -/
theorem rank_winner_choices_eq_of_matching_guarded_window :
    choice (f j).val = otherChoice (g j).val := by
  classical
  have hcore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hSimple (T : Finset (Fin K)) (i : Fin K) :
      (signedOcc (T.image f) (f i)).2.1 = (otherSignedOcc (T.image g) (g i)).2.1 ∧
      signedRoots (T.image f) (f i) = otherSignedRoots (T.image g) (g i) := by
    obtain ⟨middle, _hWord, _hOtherWord, hMarks, _hInside, _hOtherInside⟩ := hCube T
    obtain ⟨P, _hPrefix, _hOtherPrefix, hBody, hRoot⟩ := hMarks i
    exact ⟨hBody, hRoot⟩
  have hRows := rank_neighbor_rows_eq_of_signed_window_cube hRun.signed hOtherRun.signed
    hRun.tables hOtherRun.tables f g hSimple j
    (neighbor_mask_image_of_consecutive_indices f oldBase hF j hPrevious hNext)
    (neighbor_mask_image_of_consecutive_indices g newBase hG j hPrevious hNext)
  have hCost (l own q : Bool) : cost (f j) l own q = otherCost (g j) l own q :=
    ((hRows.2 own (l, q)).2).symm
  have hOldAllowed (own : Bool) : otherAllowedLeft (g j) (minimum (f j) own).1 ∧
      otherAllowedRight (g j) (minimum (f j) own).2 :=
    ⟨(hAllowed _).1.mp (hRun.minimum_allowed (f j) own).1,
      (hAllowed _).2.mp (hRun.minimum_allowed (f j) own).2⟩
  have hNewAllowed (own : Bool) : allowedLeft (f j) (otherMinimum (g j) own).1 ∧
      allowedRight (f j) (otherMinimum (g j) own).2 :=
    ⟨(hAllowed _).1.mpr (hOtherRun.minimum_allowed (g j) own).1,
      (hAllowed _).2.mpr (hOtherRun.minimum_allowed (g j) own).2⟩
  obtain ⟨hValue, hDirectional⟩ := minimum_profiles_and_left_differences_eq_of_matching_rows
    (cost (f j)) (otherCost (g j)) (allowedLeft (f j)) (allowedRight (f j))
    (otherAllowedLeft (g j)) (otherAllowedRight (g j)) (minimum (f j)) (otherMinimum (g j))
    (hRun.tables.rectangle (f j)) (hOtherRun.tables.rectangle (g j))
    (hRun.minimum_le (f j)) (hOtherRun.minimum_le (g j)) (hOtherRun.minimum_allowed (g j))
    hCost hOldAllowed hNewAllowed
  apply bool_winner_agreement_of_matching_profiles
    (fun own => cost (f j) (minimum (f j) own).1 own (minimum (f j) own).2)
    (fun own => otherCost (g j) (otherMinimum (g j) own).1 own (otherMinimum (g j) own).2)
    (choice (f j).val) (otherChoice (g j).val) hValue (hRun.winner (f j)) (hOtherRun.winner (g j))
  intro htie
  have hOldEmpty := (hRun.signed.side ∅ (f j)).unprocessed (Finset.notMem_empty _)
  have hNewEmpty := (hOtherRun.signed.side ∅ (g j)).unprocessed (Finset.notMem_empty _)
  obtain ⟨emptyMiddle, _hEmptyWord, _hOtherEmptyWord, hEmptyMarks, _hEmptyInside,
      _hOtherEmptyInside⟩ := hCube ∅
  obtain ⟨before, hOldPrefix, hNewPrefix, hBaseBody, hBaseRoot⟩ := hEmptyMarks j
  simp only [Finset.image_empty, hOldEmpty.1, hOldEmpty.2,
    hNewEmpty.1, hNewEmpty.2] at hOldPrefix hNewPrefix hBaseBody hBaseRoot
  obtain ⟨remF, remRightF, capF, rightF, midF, pF, d₁F, d₂F, d₃F, eF, tailF,
    hDiagramF, hremF, _hremRightF, hcapF, _hrawF, hbodyF, hlongF,
    _hremShortF, _hremRightShortF, _hcapShortF, _hrightShortF,
    _hcircleF, _hboundF, hfracF, hrawLongF⟩ :=
    exists_rank_winner_profile_corner_caps hRun.family hRun.signed hm hn hbound
      (by omega) hcore ∅ (f j) (Finset.notMem_empty _)
  obtain ⟨remG, remRightG, capG, rightG, midG, pG, d₁G, d₂G, d₃G, eG, tailG,
    hDiagramG, hremG, _hremRightG, hcapG, _hrawG, hbodyG, hlongG,
    _hremShortG, _hremRightShortG, _hcapShortG, _hrightShortG,
    _hcircleG, _hboundG, _hfracG, _hrawLongG⟩ :=
    exists_rank_winner_profile_corner_caps hOtherRun.family hOtherRun.signed hm hn hbound
      (by omega) hcore ∅ (g j) (Finset.notMem_empty _)
  simp only [Finset.insert_empty] at hDiagramF hcapF hbodyF hDiagramG hcapG hbodyG
  let d := (familyRoots ∅ (f j))⁻¹
  let V := ((familyRoots ∅ (f j) ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ (f j)).2.1).toWord
  have hd : d ^ n ∈ relators n s := by
    simpa only [d, inv_pow] using relators_inv_of_core n s (by omega) (by omega) hcore
      (familyRoots ∅ (f j) ^ n) (hRun.original_mark (f j)).2.1
  have hdLength : d.toWord.length = lengths (f j) := by
    simp only [d, FreeGroup.toWord_inv, FreeGroup.invRev_length]
    exact (hRun.original_mark (f j)).2.2.1
  obtain ⟨middle, hWord, hOtherWord, _hMarks, hInside, hOtherInside⟩ := hCube {j}
  simp only [Finset.image_singleton] at hWord hOtherWord hInside hOtherInside
  have hDiagrams (t : Bool) : RankComplementDiagramHypotheses m n s
      ((if t then H' else H) ++ before) V
      (if t then otherWords {g j} else words {f j})
      (if t then pG else pF) (if t then d₁G else d₁F) (if t then d₂G else d₂F)
      (if t then d₃G else d₃F) (if t then eG else eF)
      (if t then otherSignedRoots {g j} (g j) else signedRoots {f j} (f j))
      (if t then midG else midF) (if t then tailG else tailF)
      (if t then otherSignedOcc {g j} (g j) else signedOcc {f j} (f j)) d.toWord.length := by
    cases t
    · simpa only [Bool.false_eq_true, ite_false, ← hOldPrefix, hdLength] using hDiagramF
    · simpa only [ite_true, ← hNewPrefix, ← hBaseRoot, ← hBaseBody, hdLength, ← hRows.1] using
        hDiagramG
  have hDisplacement := rank_complement_middle_left_cap_displacement_eq m n hm hn hbound s
    (by omega) hcore d hd before V
    ((List.replicate 15 b.toWord).flatten ++ middle ++ (List.replicate 15 c.toWord).flatten)
    n hfracF (by simpa only [hdLength] using hrawLongF)
    (fun t => if t then otherWords {g j} else words {f j}) (hRun.family.stage {f j}).canonical
    (fun t => if t then H' else H) (fun t => if t then R' else R)
    (by
      intro t
      cases t
      · simpa only [Bool.false_eq_true, ite_false, List.append_assoc] using hWord
      · simpa only [ite_true, List.append_assoc] using hOtherWord)
    (fun t => if t then pG else pF) (fun t => if t then d₁G else d₁F)
    (fun t => if t then d₂G else d₂F) (fun t => if t then d₃G else d₃F)
    (fun t => if t then eG else eF)
    (fun t => if t then otherSignedRoots {g j} (g j) else signedRoots {f j} (f j))
    (fun t => if t then midG else midF) (fun t => if t then tailG else tailF)
    (fun t => if t then otherSignedOcc {g j} (g j) else signedOcc {f j} (f j)) hDiagrams
    (by
      intro t
      cases t
      · exact (hInside j).1
      · exact (hOtherInside j).1)
    (by
      intro t
      cases t
      · exact (hInside j).2
      · exact (hOtherInside j).2)
    (fun t => if t then capG else capF)
    (by
      intro t
      cases t
      · exact hcapF
      · exact hcapG)
  have hBaselineDisplacement : capF.length + remG.length = capG.length + remF.length := by
    simpa only [Bool.false_eq_true, ite_false, ite_true, hremF, hremG] using hDisplacement
  exact rank_winner_local_tied_label_decision_of_minimum_values
    m n hm hn hbound s hs triangles hprev A B N M
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
    otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
    otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
        otherSideCoreRoots
    otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice
        otherChoice
    hRun hOtherRun (f j) (g j) hRows.1 hBaseRoot hValue hDirectional
    remF capF rightF midF pF d₁F d₂F d₃F eF tailF hDiagramF hremF hcapF hbodyF hlongF
    remG capG rightG midG pG d₁G d₂G d₃G eG tailG hDiagramG hremG hcapG hbodyG hlongG
    hBaselineDisplacement htie

end

end BurnsideX.Proof
