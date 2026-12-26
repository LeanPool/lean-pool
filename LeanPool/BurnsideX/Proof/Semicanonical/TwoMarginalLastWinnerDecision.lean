/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.MarginalPrefixWinnerDecisions

/-! # The last winner decision with two marginal neighbors -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable
    (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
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
    (hRun : RankWinnerRunHypotheses m n r N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n r M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    {K : ℕ} (hKN : K ≤ N) (hKM : K ≤ M)
    (hCube : ∀ T : Finset (Fin K), ∀ i : Fin K,
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN i)).1 =
          (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM i)).1 ∧
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN i)).2.1 =
          (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM i)).2.1 ∧
      signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN i) =
          otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM i))
    (hGhost : K < N)
    (hMarginal : ∃ l q, cost ⟨K, hGhost⟩ l false q < 78)
    (hOtherGhost : K < M)
    (hOtherMarginal : ∃ l q, otherCost ⟨K, hOtherGhost⟩ l false q < 78)
    (j : Fin K) (hLast : j.val + 1 = K)

include m n hm hn hbound r hr triangles hprev A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hRun
    hOtherRun hKN hKM hCube hGhost hMarginal hOtherGhost hOtherMarginal j hLast in
theorem rank_last_prefix_winner_choice_eq_before_two_marginal_neighbors :
    choice j.val = otherChoice j.val := by
  classical
  let oldJ := Fin.castLE hKN j
  let newJ := Fin.castLE hKM j
  have hcore : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hSimple (T : Finset (Fin K)) (i : Fin K) := (hCube T i).2
  have hRows (k : Fin K) (hk : k.val + 1 < K) (l own q : Bool) :
      otherCost (Fin.castLE hKM k) l own q = cost (Fin.castLE hKN k) l own q :=
    ((rank_neighbor_rows_eq_of_signed_prefix_cube_at_label hRun.signed hOtherRun.signed
      hRun.tables hOtherRun.tables hKN hKM k hk
        (fun T => hSimple T k)).2 own (l, q)).2
  have hFalseRows (k : Fin K) (l own : Bool) :
      otherCost (Fin.castLE hKM k) l own false = cost (Fin.castLE hKN k) l own false :=
    ((rank_neighbor_rows_eq_of_signed_prefix_cube_with_original_right_bit
      hRun.signed hOtherRun.signed hRun.tables hOtherRun.tables hKN hKM hSimple k).2 own l).2
  have hEdges := rank_interactions_eq_of_signed_prefix_cube hRun.signed hOtherRun.signed
    rankCertificationSequence interacts otherInteracts allowedLeft allowedRight otherAllowedLeft
    otherAllowedRight hRun.policy hOtherRun.policy hKN hKM (fun T k => (hSimple T k).1)
  have hLeft (k : Fin K) (bit : Bool) :
      allowedLeft (Fin.castLE hKN k) bit ↔ otherAllowedLeft (Fin.castLE hKM k) bit := by
    constructor
    · exact rank_left_allowed_of_matching_complete_prefix_at_any_label
        hOtherRun.signed hRun.tables hOtherRun.tables hm hn hbound (by omega) hcore
        hOtherRun.family rankCertificationSequence interacts otherInteracts allowedLeft allowedRight
        otherAllowedLeft otherAllowedRight hRun.policy hOtherRun.policy hKN hKM hRows hEdges k bit
    · exact rank_left_allowed_of_matching_complete_prefix_at_any_label
        hRun.signed hOtherRun.tables hRun.tables hm hn hbound (by omega) hcore
        hRun.family rankCertificationSequence otherInteracts interacts otherAllowedLeft
            otherAllowedRight
        allowedLeft allowedRight hOtherRun.policy hRun.policy hKM hKN
        (fun k hk l own q => (hRows k hk l own q).symm) (fun i k => (hEdges i k).symm) k bit
  obtain ⟨oldLeft, oldRight, hOldSmall⟩ := hMarginal
  obtain ⟨newLeft, newRight, hNewSmall⟩ := hOtherMarginal
  have hOldCover : oldJ ⋖ (⟨K, hGhost⟩ : Fin N) := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    exact hLast
  have hNewCover : newJ ⋖ (⟨K, hOtherGhost⟩ : Fin M) := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    exact hLast
  have hOldMinimumFalse (own : Bool) : (minimum oldJ own).2 = false :=
    rank_winner_right_policy_false_of_marginal_neighbor hRun.tables hRun.policy hbound
      oldJ ⟨K, hGhost⟩ hOldCover oldLeft oldRight hOldSmall _ (hRun.minimum_allowed oldJ own).2
  have hNewMinimumFalse (own : Bool) : (otherMinimum newJ own).2 = false :=
    rank_winner_right_policy_false_of_marginal_neighbor hOtherRun.tables hOtherRun.policy hbound
      newJ ⟨K, hOtherGhost⟩ hNewCover newLeft newRight hNewSmall _
        (hOtherRun.minimum_allowed newJ own).2
  have hOldRightFalse : allowedRight oldJ false := by
    simpa only [hOldMinimumFalse false] using (hRun.minimum_allowed oldJ false).2
  have hNewRightFalse : otherAllowedRight newJ false := by
    simpa only [hNewMinimumFalse false] using (hOtherRun.minimum_allowed newJ false).2
  have hValue (own : Bool) : cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2 =
      otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2 := by
    apply le_antisymm
    · calc
        _ ≤ cost oldJ (otherMinimum newJ own).1 own false :=
          hRun.minimum_le oldJ own ((otherMinimum newJ own).1, false)
            ⟨(hLeft j _).mpr (hOtherRun.minimum_allowed newJ own).1, hOldRightFalse⟩
        _ = otherCost newJ (otherMinimum newJ own).1 own false :=
          (hFalseRows j (otherMinimum newJ own).1 own).symm
        _ = _ := by rw [hNewMinimumFalse own]
    · calc
        _ ≤ otherCost newJ (minimum oldJ own).1 own false :=
          hOtherRun.minimum_le newJ own ((minimum oldJ own).1, false)
            ⟨(hLeft j _).mp (hRun.minimum_allowed oldJ own).1, hNewRightFalse⟩
        _ = cost oldJ (minimum oldJ own).1 own false := hFalseRows j (minimum oldJ own).1 own
        _ = _ := by rw [hOldMinimumFalse own]
  have hDirectional (own : Bool) :
      otherCost newJ (otherMinimum newJ own).1 own false - otherCost newJ false own false =
        cost oldJ (minimum oldJ own).1 own false - cost oldJ false own false := by
    have hValueFalse : otherCost newJ (otherMinimum newJ own).1 own false =
        cost oldJ (minimum oldJ own).1 own false := by
      simpa only [hOldMinimumFalse own, hNewMinimumFalse own] using (hValue own).symm
    rw [hValueFalse, hFalseRows j false own]
  have hPeriod : lengths oldJ = otherLengths newJ :=
    (rank_neighbor_rows_eq_of_signed_prefix_cube_with_original_right_bit
      hRun.signed hOtherRun.signed hRun.tables hOtherRun.tables hKN hKM hSimple j).1
  have hOldEmpty := (hRun.signed.side ∅ oldJ).unprocessed (Finset.notMem_empty _)
  have hNewEmpty := (hOtherRun.signed.side ∅ newJ).unprocessed (Finset.notMem_empty _)
  have hEmpty := hCube ∅ j
  simp only [Finset.image_empty] at hEmpty
  change (signedOcc ∅ oldJ).1 = (otherSignedOcc ∅ newJ).1 ∧
    (signedOcc ∅ oldJ).2.1 = (otherSignedOcc ∅ newJ).2.1 ∧
    signedRoots ∅ oldJ = otherSignedRoots ∅ newJ at hEmpty
  rw [hOldEmpty.1, hOldEmpty.2, hNewEmpty.1, hNewEmpty.2] at hEmpty
  have hSingle := hCube {j} j
  simp only [Finset.image_singleton] at hSingle
  change (signedOcc {oldJ} oldJ).1 = (otherSignedOcc {newJ} newJ).1 ∧
    (signedOcc {oldJ} oldJ).2.1 = (otherSignedOcc {newJ} newJ).2.1 ∧
    signedRoots {oldJ} oldJ = otherSignedRoots {newJ} newJ at hSingle
  apply bool_winner_agreement_of_matching_profiles
    (fun own => cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2)
    (fun own => otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2)
    (choice j.val) (otherChoice j.val) hValue (hRun.winner oldJ) (hOtherRun.winner newJ)
  intro hTie
  obtain ⟨remF, remRightF, capF, rightF, midF, pF, d₁F, d₂F, d₃F, eF, tailF,
    hF, hremF, _hremRightF, hcapF, _hrawF, hbodyF, hlongF,
    _hremShortF, _hremRightShortF, _hcapShortF, _hrightShortF,
    _hcircleF, _hboundF, hfracF, hrawLongF⟩ :=
    exists_rank_winner_profile_corner_caps hRun.family hRun.signed hm hn hbound
      (by omega) hcore ∅ oldJ (Finset.notMem_empty _)
  obtain ⟨remG, remRightG, capG, rightG, midG, pG, d₁G, d₂G, d₃G, eG, tailG,
    hG, hremG, _hremRightG, hcapG, _hrawG, hbodyG, hlongG,
    _hremShortG, _hremRightShortG, _hcapShortG, _hrightShortG,
    _hcircleG, _hboundG, _hfracG, _hrawLongG⟩ :=
    exists_rank_winner_profile_corner_caps hOtherRun.family hOtherRun.signed hm hn hbound
      (by omega) hcore ∅ newJ (Finset.notMem_empty _)
  simp only [Finset.insert_empty] at hF hcapF hbodyF hG hcapG hbodyG
  let c := (familyRoots ∅ oldJ)⁻¹
  let V := ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
  have hc : c ^ n ∈ relators n r := by
    simpa only [c, inv_pow] using relators_inv_of_core n r (by omega) (by omega) hcore
      (familyRoots ∅ oldJ ^ n) (hRun.original_mark oldJ).2.1
  have hcLength : c.toWord.length = lengths oldJ := by
    simp only [c, FreeGroup.toWord_inv, FreeGroup.invRev_length]
    exact (hRun.original_mark oldJ).2.2.1
  have hV : V <+: (List.replicate n c.toWord).flatten := hfracF
  have hVlong : 46 * c.toWord.length ≤ V.length := by simpa only [hcLength] using hrawLongF
  have hF' : RankComplementDiagramHypotheses m n r (familyOcc ∅ oldJ).1 V
      (words {oldJ}) pF d₁F d₂F d₃F eF (signedRoots {oldJ} oldJ) midF tailF
      (signedOcc {oldJ} oldJ) c.toWord.length := by
    simpa only [hcLength] using hF
  have hG' : RankComplementDiagramHypotheses m n r (otherFamilyOcc ∅ newJ).1 V
      (otherWords {newJ}) pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ) midG tailG
      (otherSignedOcc {newJ} newJ) c.toWord.length := by
    simpa only [← hEmpty.2.2, ← hEmpty.2.1, hcLength, ← hPeriod] using hG
  have hRelative :
      let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
      (f (FreeGroup.mk (signedOcc {oldJ} oldJ).1))⁻¹ * f (FreeGroup.mk (familyOcc ∅ oldJ).1) =
        (f (FreeGroup.mk (otherSignedOcc {newJ} newJ).1))⁻¹ *
          f (FreeGroup.mk (otherFamilyOcc ∅ newJ).1) := by
    dsimp only
    rw [hSingle.1, hEmpty.1]
  have hDisplacement :=
    rank_complement_diagram_cap_displacement_eq_of_matching_body_and_prefix_classes
    m n hm hn hbound r (by omega) hcore c hc
    (familyOcc ∅ oldJ).1 (otherFamilyOcc ∅ newJ).1 V n hV hVlong
    (words {oldJ}) (otherWords {newJ}) (hRun.family.stage {oldJ}).canonical
    pF d₁F d₂F d₃F eF (signedRoots {oldJ} oldJ)
    pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ)
    midF tailF midG tailG (signedOcc {oldJ} oldJ) (otherSignedOcc {newJ} newJ)
    hF' hG' hSingle.2.1 hRelative capF capG hcapF hcapG
  have hBaselineDisplacement : capF.length + remG.length = capG.length + remF.length := by
    simpa only [hremF, hremG] using hDisplacement
  exact rank_winner_local_tied_label_decision_of_minimum_values
    m n hm hn hbound r hr triangles hprev A B N M
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
    otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
    otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
        otherSideCoreRoots
    otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice
        otherChoice
    hRun hOtherRun oldJ newJ hPeriod hEmpty.2.2 hValue hDirectional
    remF capF rightF midF pF d₁F d₂F d₃F eF tailF hF hremF hcapF hbodyF hlongF
    remG capG rightG midG pG d₁G d₂G d₃G eG tailG hG hremG hcapG hbodyG hlongG
    hBaselineDisplacement hTie

end

end BurnsideX.Proof
