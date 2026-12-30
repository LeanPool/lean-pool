/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonFrameSegments
public import LeanPool.BurnsideX.ART.Semicanonical.WinnerBoolComparison
public import LeanPool.BurnsideX.Proof.Turns.ComplementCommonMiddleCapDisplacement

/-! # Direct local tied-frame boundary congruence across actual cropped words -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A flat right axis permits the original right bit at each actual
minimum. Matching left policies and false-right rows therefore identify the
attained profiles and their left directional contributions. -/
theorem minimum_profiles_and_left_differences_eq_of_flat_right_rows
    (cost otherCost : Bool → Bool → Bool → ℚ)
    (left right otherLeft otherRight : Bool → Prop)
    (minimum otherMinimum : Bool → Bool × Bool)
    (hMin : ∀ (own : Bool) (p : Bool × Bool), left p.1 ∧ right p.2 →
      cost (minimum own).1 own (minimum own).2 ≤ cost p.1 own p.2)
    (hOtherMin : ∀ (own : Bool) (p : Bool × Bool), otherLeft p.1 ∧ otherRight p.2 →
      otherCost (otherMinimum own).1 own (otherMinimum own).2 ≤ otherCost p.1 own p.2)
    (hLeftAllowed : ∀ own, left (minimum own).1)
    (hOtherLeftAllowed : ∀ own, otherLeft (otherMinimum own).1)
    (hLeft : ∀ bit, left bit ↔ otherLeft bit)
    (hRightFalse : right false) (hOtherRightFalse : otherRight false)
    (hRows : ∀ l own, cost l own false = otherCost l own false)
    (hFlat : ∀ l own q, cost l own q = cost l own false)
    (hOtherFlat : ∀ l own q, otherCost l own q = otherCost l own false) :
    (∀ own, cost (minimum own).1 own (minimum own).2 =
      otherCost (otherMinimum own).1 own (otherMinimum own).2) ∧
    ∀ own, otherCost (otherMinimum own).1 own false - otherCost false own false =
      cost (minimum own).1 own false - cost false own false := by
  have hValue (own : Bool) : cost (minimum own).1 own (minimum own).2 =
      otherCost (otherMinimum own).1 own (otherMinimum own).2 := by
    apply le_antisymm
    · calc
        _ ≤ cost (otherMinimum own).1 own false :=
          hMin own ((otherMinimum own).1, false)
            ⟨(hLeft _).mpr (hOtherLeftAllowed own), hRightFalse⟩
        _ = otherCost (otherMinimum own).1 own false := hRows _ own
        _ = _ := (hOtherFlat _ own _).symm
    · calc
        _ ≤ otherCost (minimum own).1 own false :=
          hOtherMin own ((minimum own).1, false)
            ⟨(hLeft _).mp (hLeftAllowed own), hOtherRightFalse⟩
        _ = cost (minimum own).1 own false := (hRows _ own).symm
        _ = _ := (hFlat _ own _).symm
  refine ⟨hValue, ?_⟩
  intro own
  calc
    _ = otherCost (otherMinimum own).1 own (otherMinimum own).2 - otherCost false own false := by
      exact congrArg (fun value => value - otherCost false own false)
        (hOtherFlat (otherMinimum own).1 own (otherMinimum own).2).symm
    _ = cost (minimum own).1 own (minimum own).2 - cost false own false := by
      rw [← hValue own, ← hRows false own]
    _ = _ := by rw [hFlat]

/-- Matching attained values identify the left directional contribution.
This elementary rectangle calculation is shared by the compatibility wrappers. -/
theorem minimum_profiles_and_left_differences_eq_of_matching_rows
    (cost otherCost : Bool → Bool → Bool → ℚ)
    (left right otherLeft otherRight : Bool → Prop)
    (minimum otherMinimum : Bool → Bool × Bool)
    (hRectangle : ∀ own, cost false own false + cost true own true =
      cost true own false + cost false own true)
    (hOtherRectangle : ∀ own, otherCost false own false + otherCost true own true =
      otherCost true own false + otherCost false own true)
    (hMin : ∀ (own : Bool) (p : Bool × Bool), left p.1 ∧ right p.2 →
      cost (minimum own).1 own (minimum own).2 ≤ cost p.1 own p.2)
    (hOtherMin : ∀ (own : Bool) (p : Bool × Bool), otherLeft p.1 ∧ otherRight p.2 →
      otherCost (otherMinimum own).1 own (otherMinimum own).2 ≤ otherCost p.1 own p.2)
    (hOtherAllowed : ∀ own, otherLeft (otherMinimum own).1 ∧ otherRight (otherMinimum own).2)
    (hRows : ∀ l own q, cost l own q = otherCost l own q)
    (hOldAllowed : ∀ own, otherLeft (minimum own).1 ∧ otherRight (minimum own).2)
    (hNewAllowed : ∀ own, left (otherMinimum own).1 ∧ right (otherMinimum own).2) :
    (∀ own, cost (minimum own).1 own (minimum own).2 =
      otherCost (otherMinimum own).1 own (otherMinimum own).2) ∧
    ∀ own, otherCost (otherMinimum own).1 own false - otherCost false own false =
      cost (minimum own).1 own false - cost false own false := by
  have hValue (own : Bool) : cost (minimum own).1 own (minimum own).2 =
      otherCost (otherMinimum own).1 own (otherMinimum own).2 := by
    have hOldLe := hMin own (otherMinimum own) (hNewAllowed own)
    have hNewLe := hOtherMin own (minimum own) (hOldAllowed own)
    simp only [hRows] at hOldLe ⊢
    exact le_antisymm hOldLe hNewLe
  refine ⟨hValue, ?_⟩
  intro own
  exact (directional_minimum_differences_eq_of_attained_full_value
    (fun l q => cost l own q) (fun l q => otherCost l own q)
    (hRectangle own) (hOtherRectangle own) otherLeft otherRight (minimum own) (otherMinimum own)
    (false, false) (hOtherAllowed own) (hOtherMin own)
    (hRows false own false).symm (hValue own).symm
    ⟨(minimum own).1, (hOldAllowed own).1, by simp only [hRows]⟩
    ⟨(minimum own).2, (hOldAllowed own).2, by simp only [hRows]⟩).1

section LocalTiedFrame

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
    (hRun : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hOtherRun : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners)
    (oldJ : Fin N) (newJ : Fin M)
    (hPeriod : lengths oldJ = otherLengths newJ)
    (hBaseRoot : familyRoots ∅ oldJ = otherFamilyRoots ∅ newJ)
    (hDirectional : ∀ own,
      otherCost newJ (otherMinimum newJ own).1 own false - otherCost newJ false own false =
        cost oldJ (minimum oldJ own).1 own false - cost oldJ false own false)

include hRun hOtherRun hPeriod hDirectional in
private theorem equal_left_cap_sums_of_minimum_differences
    (hOldSub : ∀ own, corners oldJ own ⊆ Finset.univ.erase oldJ)
    (hNewSub : ∀ own, otherCorners newJ own ⊆ Finset.univ.erase newJ)
    (hOldLeft : ∀ own i, i ⋖ oldJ → (i ∈ corners oldJ own ↔ (minimum oldJ own).1 = true))
    (hNewLeft : ∀ own i, i ⋖ newJ → (i ∈ otherCorners newJ own ↔ (otherMinimum newJ own).1 = true))
    (own : Bool) :
    (signedLeft (if own then insert oldJ (corners oldJ own) else corners oldJ own) oldJ).length +
      (otherSignedLeft (if own then {newJ} else ∅) newJ).length =
    (otherSignedLeft (if own then insert newJ (otherCorners newJ own) else otherCorners newJ
        own) newJ).length +
      (signedLeft (if own then {oldJ} else ∅) oldJ).length := by
  have hold := rank_signed_left_cap_cost_difference hRun.signed hRun.family.graph hRun.tables own
    oldJ (corners oldJ own) ∅ (hOldSub own) (Finset.empty_subset _)
    (minimum oldJ own).1 false false (hOldLeft own)
    (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
    (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
  have hnew := rank_signed_left_cap_cost_difference hOtherRun.signed hOtherRun.family.graph
      hOtherRun.tables own
    newJ (otherCorners newJ own) ∅ (hNewSub own) (Finset.empty_subset _)
    (otherMinimum newJ own).1 false false (hNewLeft own)
    (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
    (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
  have hratio := hold.trans ((hDirectional own).symm.trans hnew.symm)
  rw [← hPeriod] at hratio
  have hden : (lengths oldJ : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (hRun.tables.period_pos oldJ))
  have hnum := (div_left_inj₀ hden).mp hratio
  have hsum :
      ((signedLeft (if own then insert oldJ (corners oldJ own) else corners oldJ own)
          oldJ).length : ℚ) +
        (otherSignedLeft (if own then {newJ} else ∅) newJ).length =
      ((otherSignedLeft (if own then insert newJ (otherCorners newJ own) else otherCorners newJ
          own) newJ).length : ℚ) +
        (signedLeft (if own then {oldJ} else ∅) oldJ).length := by
    simpa only [Finset.insert_empty] using (show
      ((signedLeft (if own then insert oldJ (corners oldJ own) else corners oldJ own)
          oldJ).length : ℚ) +
        (otherSignedLeft (if own then insert newJ ∅ else ∅) newJ).length =
      ((otherSignedLeft (if own then insert newJ (otherCorners newJ own) else otherCorners newJ
          own) newJ).length : ℚ) +
        (signedLeft (if own then insert oldJ ∅ else ∅) oldJ).length from by linarith only [hnum])
  exact_mod_cast hsum

include m n hm hn hbound s hs triangles hprev A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners hRun hOtherRun oldJ newJ
    hPeriod hBaseRoot hDirectional in
/-- Actual cap and circle transport uses only the attained left minimum contributions. -/
theorem exists_rank_winner_local_tied_frame_boundary_congruence_of_left_minimum_differences
    (oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle : List (Fin m × Bool))
    (oldcycles oldIu oldIv oldFu oldFv : ℕ) (oldshifted : FreeGroup (Fin m))
    (oldu₀ oldv₀ oldc oldd : List (Fin m × Bool))
    (oldp oldd₁ oldd₂ oldd₃ olde : FreeGroup (Fin m)) (oldtail : List (Fin m × Bool))
    (newremovedLeft newremovedRight newcapLeft newcapRight newmiddle : List (Fin m × Bool))
    (newcycles newIu newIv newFu newFv : ℕ) (newshifted : FreeGroup (Fin m))
    (newu₀ newv₀ newc newd : List (Fin m × Bool))
    (newp newd₁ newd₂ newd₃ newe : FreeGroup (Fin m)) (newtail : List (Fin m × Bool))
    (hOldFrame : RankWinnerTiedFrameHypotheses m n s N lengths words familyOcc signedOcc
        familyRoots signedRoots signedLeft corners oldJ
      oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle oldcycles oldIu oldIv oldFu
          oldFv oldshifted oldu₀ oldv₀ oldc oldd oldp oldd₁ oldd₂ oldd₃ olde oldtail)
    (hNewFrame : RankWinnerTiedFrameHypotheses m n s M otherLengths otherWords otherFamilyOcc
        otherSignedOcc otherFamilyRoots otherSignedRoots otherSignedLeft otherCorners newJ
      newremovedLeft newremovedRight newcapLeft newcapRight newmiddle newcycles newIu newIv newFu
          newFv newshifted newu₀ newv₀ newc newd newp newd₁ newd₂ newd₃ newe newtail)
    (remF capF rightF midF : List (Fin m × Bool))
    (pF d₁F d₂F d₃F eF : FreeGroup (Fin m)) (tailF : List (Fin m × Bool))
    (hF : RankComplementDiagramHypotheses m n s (familyOcc ∅ oldJ).1
      ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
      (words {oldJ}) pF d₁F d₂F d₃F eF (signedRoots {oldJ} oldJ) midF tailF
      (signedOcc {oldJ} oldJ) (lengths oldJ))
    (hremF : remF = d₂F.toWord)
    (hcapF : (signedOcc {oldJ} oldJ).1 ++ capF = pF.toWord ++ d₃F.toWord)
    (hbodyF : (signedOcc {oldJ} oldJ).2.1 = capF ++ midF ++ rightF)
    (hlongF : 16 * lengths oldJ ≤ midF.length)
    (remG capG rightG midG : List (Fin m × Bool))
    (pG d₁G d₂G d₃G eG : FreeGroup (Fin m)) (tailG : List (Fin m × Bool))
    (hG : RankComplementDiagramHypotheses m n s (otherFamilyOcc ∅ newJ).1
      ((otherFamilyRoots ∅ newJ ^ n)⁻¹ * FreeGroup.mk (otherFamilyOcc ∅ newJ).2.1).toWord
      (otherWords {newJ}) pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ) midG tailG
      (otherSignedOcc {newJ} newJ) (otherLengths newJ))
    (hremG : remG = d₂G.toWord)
    (hcapG : (otherSignedOcc {newJ} newJ).1 ++ capG = pG.toWord ++ d₃G.toWord)
    (hbodyG : (otherSignedOcc {newJ} newJ).2.1 = capG ++ midG ++ rightG)
    (hlongG : 16 * otherLengths newJ ≤ midG.length)
    (hBaselineDisplacement : capF.length + remG.length = capG.length + remF.length) :
    ∃ origin : ℕ,
      (otherFamilyRoots (otherCorners newJ true) newJ ^ n).toWord =
        (familyRoots (corners oldJ true) oldJ ^ n).toWord.rotate origin ∧
      Nat.ModEq (2 * (familyRoots (corners oldJ true) oldJ ^ n).toWord.length)
        (((otherSignedLeft (otherCorners newJ true) newJ).length + newcapLeft.length) +
          ((signedLeft (corners oldJ false) oldJ).length + oldremovedLeft.length) + 2 * origin)
        (((signedLeft (corners oldJ true) oldJ).length + oldcapLeft.length) +
          ((otherSignedLeft (otherCorners newJ false) newJ).length + newremovedLeft.length)) := by
  classical
  have hcore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hOldNot (own : Bool) : oldJ ∉ corners oldJ own := by
    intro h
    rcases (hRun.corner oldJ own oldJ).mp h with h | h
    · exact (lt_irrefl _) h.1.lt
    · exact (lt_irrefl _) h.1.lt
  have hNewNot (own : Bool) : newJ ∉ otherCorners newJ own := by
    intro h
    rcases (hOtherRun.corner newJ own newJ).mp h with h | h
    · exact (lt_irrefl _) h.1.lt
    · exact (lt_irrefl _) h.1.lt
  have hOldSub (own : Bool) : corners oldJ own ⊆ Finset.univ.erase oldJ :=
    fun i hi => Finset.mem_erase.mpr ⟨fun he => hOldNot own (he ▸ hi), Finset.mem_univ i⟩
  have hNewSub (own : Bool) : otherCorners newJ own ⊆ Finset.univ.erase newJ :=
    fun i hi => Finset.mem_erase.mpr ⟨fun he => hNewNot own (he ▸ hi), Finset.mem_univ i⟩
  have hOldLeft (own : Bool) (i : Fin N) (hi : i ⋖ oldJ) :
      i ∈ corners oldJ own ↔ (minimum oldJ own).1 = true := by
    rw [hRun.corner]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact False.elim (lt_asymm hi.lt h.1.lt)
    · exact fun h => Or.inl ⟨hi, h⟩
  have hNewLeft (own : Bool) (i : Fin M) (hi : i ⋖ newJ) :
      i ∈ otherCorners newJ own ↔ (otherMinimum newJ own).1 = true := by
    rw [hOtherRun.corner]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact False.elim (lt_asymm hi.lt h.1.lt)
    · exact fun h => Or.inl ⟨hi, h⟩
  have hMin := equal_left_cap_sums_of_minimum_differences
    m n s A B N M lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
    sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
    cost interacts allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots
    otherWords otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc
    otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
    otherSideCoreRoots otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum
    otherCorners hRun hOtherRun oldJ newJ hPeriod hDirectional hOldSub hNewSub hOldLeft hNewLeft
  obtain ⟨hOD, hOR, _hORR, hOC, _hORaw, hOB, hOLong, _hORS, _hORRS, _hOCS, _hOCRS,
    _hOIu, _hOIv, _hOP⟩ := hOldFrame.geometry
  obtain ⟨hND, hNR, _hNRR, hNC, _hNRaw, hNB, hNLong, _hNRS, _hNRRS, _hNCS, _hNCRS,
    _hNIu, _hNIv, _hNP⟩ := hNewFrame.geometry
  have hOldWalk := rank_winner_profile_coupled_signed_traversal_eq hRun.family hRun.signed
    hm hn hbound hs hcore oldJ (corners oldJ true) ∅ (hOldSub true) (Finset.empty_subset _)
    oldremovedLeft oldcapLeft oldcapRight oldmiddle oldp oldd₁ oldd₂ oldd₃ olde oldtail
    hOD hOR hOC hOB hOLong
    remF capF rightF midF pF d₁F d₂F d₃F eF tailF
    (by simpa only [Finset.insert_empty] using hF) hremF
    (by simpa only [Finset.insert_empty] using hcapF)
    (by simpa only [Finset.insert_empty] using hbodyF) hlongF
  have hNewWalk := rank_winner_profile_coupled_signed_traversal_eq hOtherRun.family hOtherRun.signed
    hm hn hbound hs hcore newJ (otherCorners newJ true) ∅ (hNewSub true) (Finset.empty_subset _)
    newremovedLeft newcapLeft newcapRight newmiddle newp newd₁ newd₂ newd₃ newe newtail
    hND hNR hNC hNB hNLong
    remG capG rightG midG pG d₁G d₂G d₃G eG tailG
    (by simpa only [Finset.insert_empty] using hG) hremG
    (by simpa only [Finset.insert_empty] using hcapG)
    (by simpa only [Finset.insert_empty] using hbodyG) hlongG
  simp only [Finset.insert_empty] at hOldWalk hNewWalk
  have hOldAlign : (familyRoots (corners oldJ true) oldJ ^ n).toWord.rotate
      (signedLeft (corners oldJ true) oldJ).length =
        (familyRoots ∅ oldJ ^ n).toWord.rotate (signedLeft ∅ oldJ).length := by
    have h₁ := rank_signed_profile_core_circle_phase hRun.signed (by omega) (by omega)
      (corners oldJ true) oldJ
    have h₂ := rank_signed_profile_core_circle_phase hRun.signed (by omega) (by omega) ∅ oldJ
    rw [((hRun.signed.side _ _).unprocessed (hOldNot true)).2] at h₁
    rw [((hRun.signed.side ∅ _).unprocessed (Finset.notMem_empty _)).2] at h₂
    simp only [hOldNot true, Finset.notMem_empty, ite_false] at h₁ h₂
    exact h₁.trans h₂.symm
  have hNewAlign : (otherFamilyRoots (otherCorners newJ true) newJ ^ n).toWord.rotate
      (otherSignedLeft (otherCorners newJ true) newJ).length =
        (otherFamilyRoots ∅ newJ ^ n).toWord.rotate (otherSignedLeft ∅ newJ).length := by
    have h₁ := rank_signed_profile_core_circle_phase hOtherRun.signed (by omega) (by omega)
      (otherCorners newJ true) newJ
    have h₂ := rank_signed_profile_core_circle_phase hOtherRun.signed (by omega) (by omega) ∅ newJ
    rw [((hOtherRun.signed.side _ _).unprocessed (hNewNot true)).2] at h₁
    rw [((hOtherRun.signed.side ∅ _).unprocessed (Finset.notMem_empty _)).2] at h₂
    simp only [hNewNot true, Finset.notMem_empty, ite_false] at h₁ h₂
    exact h₁.trans h₂.symm
  have hPositive : 0 < (familyRoots (corners oldJ true) oldJ ^ n).toWord.length := by
    have hRel := (hRun.family.stage (corners oldJ true)).relator oldJ
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hOldNot true⟩)
    have hp := root_properties_of_pow_mem_relators n s (by omega) (by omega) _ hRel
    rw [word_pow_of_cyclicallyReduced _ hp.2 n, PowerRemainder.length_flatten_replicate]
    have hroot : 0 < (familyRoots (corners oldJ true) oldJ).toWord.length := by
      apply List.length_pos_iff.mpr
      exact fun hnil => hp.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hnil)
    exact Nat.mul_pos (by omega) hroot
  have hMin₀ := hMin false
  have hMin₁ := hMin true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hMin₀ hMin₁
  have hPhase :
      (otherFamilyRoots (otherCorners newJ true) newJ ^ n).toWord.rotate
        ((otherSignedLeft (otherCorners newJ true) newJ).length + (signedLeft ∅ oldJ).length) =
      (familyRoots (corners oldJ true) oldJ ^ n).toWord.rotate
        ((signedLeft (corners oldJ true) oldJ).length + (otherSignedLeft ∅ newJ).length) := by
    calc
      _ = (otherFamilyRoots ∅ newJ ^ n).toWord.rotate
            ((otherSignedLeft ∅ newJ).length + (signedLeft ∅ oldJ).length) := by
        simpa only [List.rotate_rotate] using
          congrArg (fun w => w.rotate (signedLeft ∅ oldJ).length) hNewAlign
      _ = _ := by
        rw [← hBaseRoot]
        simpa only [List.rotate_rotate, Nat.add_comm] using
          (congrArg (fun w => w.rotate (otherSignedLeft ∅ newJ).length) hOldAlign).symm
  apply exists_direct_boundary_phase_origin _ _ hPositive
    ((signedLeft (corners oldJ true) oldJ).length + (otherSignedLeft ∅ newJ).length)
    ((otherSignedLeft (otherCorners newJ true) newJ).length + (signedLeft ∅ oldJ).length)
    ((signedLeft (corners oldJ false) oldJ).length + oldremovedLeft.length)
    ((signedLeft (corners oldJ true) oldJ).length + oldcapLeft.length)
    ((otherSignedLeft (otherCorners newJ false) newJ).length + newremovedLeft.length)
    ((otherSignedLeft (otherCorners newJ true) newJ).length + newcapLeft.length)
    hPhase
  omega

end LocalTiedFrame

/-- The positioned tied-frame pieces agree from their left minimum contributions. -/
theorem rank_winner_local_tied_frame_segments_eq_of_left_minimum_differences (m n : ℕ) (hm : 2 ≤
    m) (hn : Odd n)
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
    (hRun : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hOtherRun : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners)
    (oldJ : Fin N) (newJ : Fin M)
    (hPeriod : lengths oldJ = otherLengths newJ)
    (hBaseRoot : familyRoots ∅ oldJ = otherFamilyRoots ∅ newJ)
    (hDirectional : ∀ own,
      otherCost newJ (otherMinimum newJ own).1 own false - otherCost newJ false own false =
        cost oldJ (minimum oldJ own).1 own false - cost oldJ false own false)
    (oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle : List (Fin m × Bool))
    (oldcycles oldIu oldIv oldFu oldFv : ℕ) (oldshifted : FreeGroup (Fin m))
    (oldu₀ oldv₀ oldc oldd : List (Fin m × Bool))
    (oldp oldd₁ oldd₂ oldd₃ olde : FreeGroup (Fin m)) (oldtail : List (Fin m × Bool))
    (newremovedLeft newremovedRight newcapLeft newcapRight newmiddle : List (Fin m × Bool))
    (newcycles newIu newIv newFu newFv : ℕ) (newshifted : FreeGroup (Fin m))
    (newu₀ newv₀ newc newd : List (Fin m × Bool))
    (newp newd₁ newd₂ newd₃ newe : FreeGroup (Fin m)) (newtail : List (Fin m × Bool))
    (hOldFrame : RankWinnerTiedFrameHypotheses m n s N lengths words familyOcc signedOcc
        familyRoots signedRoots signedLeft corners oldJ
      oldremovedLeft oldremovedRight oldcapLeft oldcapRight oldmiddle oldcycles oldIu oldIv oldFu
          oldFv oldshifted oldu₀ oldv₀ oldc oldd oldp oldd₁ oldd₂ oldd₃ olde oldtail)
    (hNewFrame : RankWinnerTiedFrameHypotheses m n s M otherLengths otherWords otherFamilyOcc
        otherSignedOcc otherFamilyRoots otherSignedRoots otherSignedLeft otherCorners newJ
      newremovedLeft newremovedRight newcapLeft newcapRight newmiddle newcycles newIu newIv newFu
          newFv newshifted newu₀ newv₀ newc newd newp newd₁ newd₂ newd₃ newe newtail)
    (remF capF rightF midF : List (Fin m × Bool))
    (pF d₁F d₂F d₃F eF : FreeGroup (Fin m)) (tailF : List (Fin m × Bool))
    (hF : RankComplementDiagramHypotheses m n s (familyOcc ∅ oldJ).1
      ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
      (words {oldJ}) pF d₁F d₂F d₃F eF (signedRoots {oldJ} oldJ) midF tailF
      (signedOcc {oldJ} oldJ) (lengths oldJ))
    (hremF : remF = d₂F.toWord)
    (hcapF : (signedOcc {oldJ} oldJ).1 ++ capF = pF.toWord ++ d₃F.toWord)
    (hbodyF : (signedOcc {oldJ} oldJ).2.1 = capF ++ midF ++ rightF)
    (hlongF : 16 * lengths oldJ ≤ midF.length)
    (remG capG rightG midG : List (Fin m × Bool))
    (pG d₁G d₂G d₃G eG : FreeGroup (Fin m)) (tailG : List (Fin m × Bool))
    (hG : RankComplementDiagramHypotheses m n s (otherFamilyOcc ∅ newJ).1
      ((otherFamilyRoots ∅ newJ ^ n)⁻¹ * FreeGroup.mk (otherFamilyOcc ∅ newJ).2.1).toWord
      (otherWords {newJ}) pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ) midG tailG
      (otherSignedOcc {newJ} newJ) (otherLengths newJ))
    (hremG : remG = d₂G.toWord)
    (hcapG : (otherSignedOcc {newJ} newJ).1 ++ capG = pG.toWord ++ d₃G.toWord)
    (hbodyG : (otherSignedOcc {newJ} newJ).2.1 = capG ++ midG ++ rightG)
    (hlongG : 16 * otherLengths newJ ≤ midG.length)
    (hBaselineDisplacement : capF.length + remG.length = capG.length + remF.length) :
    newu₀ = oldu₀ ∧ newv₀ = oldv₀ ∧ newc = oldc ∧ newd = oldd := by
  obtain ⟨origin, hcircle, hboundary⟩ :=
    exists_rank_winner_local_tied_frame_boundary_congruence_of_left_minimum_differences
    m n hm hn hbound s hs triangles hprev A B N M
    (hRun := hRun) (hOtherRun := hOtherRun) (oldJ := oldJ) (newJ := newJ)
    (hPeriod := hPeriod) (hBaseRoot := hBaseRoot)
    (hDirectional := hDirectional)
    (hOldFrame := hOldFrame) (hNewFrame := hNewFrame)
    (hF := hF) (hremF := hremF) (hcapF := hcapF) (hbodyF := hbodyF) (hlongF := hlongF)
    (hG := hG) (hremG := hremG) (hcapG := hcapG) (hbodyG := hbodyG) (hlongG := hlongG)
    (hBaselineDisplacement := hBaselineDisplacement)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, holdU, holdV, hOldProfile⟩ := hOldFrame.geometry
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnewU, hnewV, hNewProfile⟩ := hNewFrame.geometry
  let circle := (familyRoots (corners oldJ true) oldJ ^ n).toWord
  have hold := boundary_lift_sum_modEq circle.length oldcycles oldIu oldIv
    _ _ oldremovedLeft.length oldcapLeft.length holdU holdV
  have hnew := boundary_lift_sum_modEq
    (otherFamilyRoots (otherCorners newJ true) newJ ^ n).toWord.length newcycles newIu newIv
    _ _ newremovedLeft.length newcapLeft.length hnewU hnewV
  have hlength : (otherFamilyRoots (otherCorners newJ true) newJ ^ n).toWord.length =
      circle.length := by
    simpa only [circle, List.length_rotate] using congrArg List.length hcircle
  rw [hlength] at hnew
  have hphase : (newIu + newIv + 2 * origin) % (2 * circle.length) =
      (oldIu + oldIv) % (2 * circle.length) := by
    simpa only [Nat.ModEq, circle] using boundary_lift_direct_congruence
      _ (oldIu + oldIv) (newIu + newIv) _ _ _ _ origin hold hnew hboundary
  obtain ⟨k, cycles, hlift⟩ := exists_nonnegative_even_cut_lift circle.length
    (oldIu + oldIv) (newIu + newIv) origin hphase
  have hrotation : circle.rotate (origin + circle.length * k) = circle.rotate origin := by
    calc
      _ = circle.rotate (circle.length * k + origin) := congrArg circle.rotate (Nat.add_comm _ _)
      _ = (circle.rotate (circle.length * k)).rotate origin := (List.rotate_rotate _ _ _).symm
      _ = _ := by rw [List.rotate_length_mul]
  have hOldNot : oldJ ∉ corners oldJ true := by
    intro hmem
    rcases (hRun.corner oldJ true oldJ).mp hmem with h | h
    · exact (lt_irrefl _) h.1.lt
    · exact (lt_irrefl _) h.1.lt
  have hNewNot : newJ ∉ otherCorners newJ true := by
    intro hmem
    rcases (hOtherRun.corner newJ true newJ).mp hmem with h | h
    · exact (lt_irrefl _) h.1.lt
    · exact (lt_irrefl _) h.1.lt
  have hOldCyc := (root_properties_of_pow_mem_relators n s (by omega) (by omega)
    (familyRoots (corners oldJ true) oldJ)
      ((hRun.family.stage _).relator _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hOldNot⟩))).2
  have hNewCyc := (root_properties_of_pow_mem_relators n s (by omega) (by omega)
    (otherFamilyRoots (otherCorners newJ true) newJ)
      ((hOtherRun.family.stage _).relator _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNewNot⟩))).2
  exact winner_profile_frame_segments_eq_of_translated_start_sums (by omega) (by omega)
    _ oldshifted _ newshifted _ _ _ _ oldIu oldIv oldFu oldFv newIu newIv newFu newFv
    oldu₀ oldv₀ oldc oldd newu₀ newv₀ newc newd hOldProfile hNewProfile hOldCyc hNewCyc
    (origin + circle.length * k) cycles (by
      change _ = circle.rotate (origin + circle.length * k)
      rw [hrotation]
      exact hcircle) (by simpa only [circle, Nat.mul_assoc] using hlift)

/-- The actual tied choices agree from attained profile values and left contributions. -/
theorem rank_winner_local_tied_label_decision_of_minimum_values (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
    (oldJ : Fin N) (newJ : Fin M)
    (hPeriod : lengths oldJ = otherLengths newJ)
    (hBaseRoot : familyRoots ∅ oldJ = otherFamilyRoots ∅ newJ)
    (hValue : ∀ own, cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2 =
      otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2)
    (hDirectional : ∀ own,
      otherCost newJ (otherMinimum newJ own).1 own false - otherCost newJ false own false =
        cost oldJ (minimum oldJ own).1 own false - cost oldJ false own false)
    (remF capF rightF midF : List (Fin m × Bool))
    (pF d₁F d₂F d₃F eF : FreeGroup (Fin m)) (tailF : List (Fin m × Bool))
    (hF : RankComplementDiagramHypotheses m n s (familyOcc ∅ oldJ).1
      ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
      (words {oldJ}) pF d₁F d₂F d₃F eF (signedRoots {oldJ} oldJ) midF tailF
      (signedOcc {oldJ} oldJ) (lengths oldJ))
    (hremF : remF = d₂F.toWord)
    (hcapF : (signedOcc {oldJ} oldJ).1 ++ capF = pF.toWord ++ d₃F.toWord)
    (hbodyF : (signedOcc {oldJ} oldJ).2.1 = capF ++ midF ++ rightF)
    (hlongF : 16 * lengths oldJ ≤ midF.length)
    (remG capG rightG midG : List (Fin m × Bool))
    (pG d₁G d₂G d₃G eG : FreeGroup (Fin m)) (tailG : List (Fin m × Bool))
    (hG : RankComplementDiagramHypotheses m n s (otherFamilyOcc ∅ newJ).1
      ((otherFamilyRoots ∅ newJ ^ n)⁻¹ * FreeGroup.mk (otherFamilyOcc ∅ newJ).2.1).toWord
      (otherWords {newJ}) pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ) midG tailG
      (otherSignedOcc {newJ} newJ) (otherLengths newJ))
    (hremG : remG = d₂G.toWord)
    (hcapG : (otherSignedOcc {newJ} newJ).1 ++ capG = pG.toWord ++ d₃G.toWord)
    (hbodyG : (otherSignedOcc {newJ} newJ).2.1 = capG ++ midG ++ rightG)
    (hlongG : 16 * otherLengths newJ ≤ midG.length)
    (hBaselineDisplacement : capF.length + remG.length = capG.length + remF.length)
    (htie : cost oldJ (minimum oldJ false).1 false (minimum oldJ false).2 =
      cost oldJ (minimum oldJ true).1 true (minimum oldJ true).2) :
    choice oldJ.val = otherChoice newJ.val := by
  classical
  have hOtherTie : otherCost newJ (otherMinimum newJ false).1 false (otherMinimum newJ false).2 =
      otherCost newJ (otherMinimum newJ true).1 true (otherMinimum newJ true).2 :=
    (hValue false).symm.trans (htie.trans (hValue true))
  obtain ⟨oldremovedLeft, oldremovedRight, oldcapLeft, oldcapRight, oldmiddle, oldcycles, oldIu,
      oldIv,
    oldFu, oldFv, oldshifted, oldu₀, oldv₀, oldc, oldd, oldp, oldd₁, oldd₂, oldd₃, olde, oldtail,
    oldhdiagram, oldhremovedLeft, oldhremovedRight, oldhleft, oldhraw, oldhbody, oldhlong,
    oldhremovedLeftShort, oldhremovedRightShort, oldhcapLeftShort, oldhcapRightShort, oldhIu,
        oldhIv,
    oldhframe, oldhkeys⟩ := hRun.tie oldJ htie
  obtain ⟨oldkey, oldhleast, oldhchoice⟩ := oldhkeys
  obtain ⟨newremovedLeft, newremovedRight, newcapLeft, newcapRight, newmiddle, newcycles, newIu,
      newIv,
    newFu, newFv, newshifted, newu₀, newv₀, newc, newd, newp, newd₁, newd₂, newd₃, newe, newtail,
    newhdiagram, newhremovedLeft, newhremovedRight, newhleft, newhraw, newhbody, newhlong,
    newhremovedLeftShort, newhremovedRightShort, newhcapLeftShort, newhcapRightShort, newhIu,
        newhIv,
    newhframe, newhkeys⟩ := hOtherRun.tie newJ hOtherTie
  obtain ⟨newkey, newhleast, newhchoice⟩ := newhkeys
  have hSegments := rank_winner_local_tied_frame_segments_eq_of_left_minimum_differences
    m n hm hn hbound s hs triangles hprev A B N M
    (hRun := hRun.toRankWinnerComparisonDataHypotheses)
    (hOtherRun := hOtherRun.toRankWinnerComparisonDataHypotheses) (oldJ := oldJ) (newJ := newJ)
    (hPeriod := hPeriod) (hBaseRoot := hBaseRoot)
    (hDirectional := hDirectional)
    (hOldFrame := ⟨⟨oldhdiagram, oldhremovedLeft, oldhremovedRight, oldhleft, oldhraw, oldhbody,
      oldhlong, oldhremovedLeftShort, oldhremovedRightShort, oldhcapLeftShort, oldhcapRightShort,
      oldhIu, oldhIv, oldhframe⟩⟩)
    (hNewFrame := ⟨⟨newhdiagram, newhremovedLeft, newhremovedRight, newhleft, newhraw, newhbody,
      newhlong, newhremovedLeftShort, newhremovedRightShort, newhcapLeftShort, newhcapRightShort,
      newhIu, newhIv, newhframe⟩⟩)
    (hF := hF) (hremF := hremF) (hcapF := hcapF) (hbodyF := hbodyF) (hlongF := hlongF)
    (hG := hG) (hremG := hremG) (hcapG := hcapG) (hbodyG := hbodyG) (hlongG := hlongG)
    (hBaselineDisplacement := hBaselineDisplacement)
  simp only [hSegments.1, hSegments.2.1, hSegments.2.2.1, hSegments.2.2.2] at newhleast newhchoice
  have hKey : oldkey = newkey := le_antisymm (oldhleast.2 newhleast.1) (newhleast.2 oldhleast.1)
  rw [← hKey] at newhchoice
  have hChoice := bool_decisions_of_side_membership (choice oldJ.val) (otherChoice newJ.val)
    False _ _ oldhchoice newhchoice (by simp only [ite_false])
  simpa only [ite_false] using hChoice

end BurnsideX.Proof
