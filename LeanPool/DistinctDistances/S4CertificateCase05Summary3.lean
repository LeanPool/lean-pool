/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase05Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 3 of certificate case 5
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 5. -/
noncomputable def case05Summary3 : PackedSummary := s4_summary% 5, case05Rows3

-- Replay each quarter separately so the kernel can release memory between checks.
private noncomputable def leftRows : WTree Tag := s4_subtree% case05Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case05Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 5, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 5, rightRows

private noncomputable def leftFirstRows : WTree Tag := s4_subtree% leftRows 1 0

private noncomputable def leftSecondRows : WTree Tag := s4_subtree% leftRows 1 1

private noncomputable def leftFirstSummary : PackedSummary :=
  s4_summary% 5, leftFirstRows

private noncomputable def leftSecondSummary : PackedSummary :=
  s4_summary% 5, leftSecondRows

private theorem leftFirstSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 5) (caseY.get 6)
      leftFirstRows = leftFirstSummary := by
  s4_check_equality

private theorem leftFirstSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 5) (caseY.get 6)
      leftFirstRows = leftFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows leftFirstSharedReplayIntegerRows

private theorem leftFirstReplay :
    replaySummaryWithCachedRows (caseY.get 5) (caseY.get 6)
      leftFirstRows = leftFirstSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries leftFirstSharedReplay

private theorem leftSecondSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 5) (caseY.get 6)
      leftSecondRows = leftSecondSummary := by
  s4_check_equality

private theorem leftSecondSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 5) (caseY.get 6)
      leftSecondRows = leftSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows leftSecondSharedReplayIntegerRows

private theorem leftSecondReplay :
    replaySummaryWithCachedRows (caseY.get 5) (caseY.get 6)
      leftSecondRows = leftSecondSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries leftSecondSharedReplay

private theorem leftCombinedSummary :
    leftFirstSummary.combine leftSecondSummary = leftSummary := by
  s4_check_equality

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 5) (caseY.get 6) leftRows = leftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : leftRows = .node leftFirstRows leftSecondRows)
      leftFirstReplay leftSecondReplay leftCombinedSummary

private noncomputable def rightFirstRows : WTree Tag := s4_subtree% rightRows 1 0

private noncomputable def rightSecondRows : WTree Tag := s4_subtree% rightRows 1 1

private noncomputable def rightFirstSummary : PackedSummary :=
  s4_summary% 5, rightFirstRows

private noncomputable def rightSecondSummary : PackedSummary :=
  s4_summary% 5, rightSecondRows

private theorem rightFirstSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 5) (caseY.get 6)
      rightFirstRows = rightFirstSummary := by
  s4_check_equality

private theorem rightFirstSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 5) (caseY.get 6)
      rightFirstRows = rightFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows rightFirstSharedReplayIntegerRows

private theorem rightFirstReplay :
    replaySummaryWithCachedRows (caseY.get 5) (caseY.get 6)
      rightFirstRows = rightFirstSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries rightFirstSharedReplay

-- Check the branch containing the long band rows in smaller pieces.
private noncomputable def bandFirstRows : WTree Tag := s4_subtree% rightSecondRows 1 0

private noncomputable def bandSecondRows : WTree Tag := s4_subtree% rightSecondRows 1 1

private noncomputable def bandFirstSummary : PackedSummary := s4_summary% 5, bandFirstRows

private noncomputable def bandSecondSummary : PackedSummary := s4_summary% 5, bandSecondRows

private theorem bandFirstCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 5) (caseY.get 6)
      bandFirstRows = bandFirstSummary := by
  s4_check_equality

private theorem bandFirstChecked :
    replaySummaryWithSharedEntries (caseY.get 5) (caseY.get 6)
      bandFirstRows = bandFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandFirstCheckedIntegerRows

private noncomputable def bandSecondLeftRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 0

private noncomputable def bandSecondRightRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 1

private noncomputable def bandSecondLeftSummary : PackedSummary :=
  s4_summary% 5, bandSecondLeftRows

private noncomputable def bandSecondRightSummary : PackedSummary :=
  s4_summary% 5, bandSecondRightRows

private theorem bandSecondLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 5) (caseY.get 6)
      bandSecondLeftRows = bandSecondLeftSummary := by
  s4_check_equality

private theorem bandSecondLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 5) (caseY.get 6)
      bandSecondLeftRows = bandSecondLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondLeftCheckedIntegerRows

private noncomputable def bandSecondRightLeftRows : WTree Tag :=
  s4_subtree% bandSecondRightRows 1 0

private noncomputable def bandSecondRightRightRows : WTree Tag :=
  s4_subtree% bandSecondRightRows 1 1

private noncomputable def bandSecondRightLeftSummary : PackedSummary :=
  s4_summary% 5, bandSecondRightLeftRows

private noncomputable def bandSecondRightRightSummary : PackedSummary :=
  s4_summary% 5, bandSecondRightRightRows

private theorem bandSecondRightLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 5) (caseY.get 6)
      bandSecondRightLeftRows = bandSecondRightLeftSummary := by
  s4_check_equality

private theorem bandSecondRightLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 5) (caseY.get 6)
      bandSecondRightLeftRows = bandSecondRightLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondRightLeftCheckedIntegerRows

private theorem bandSecondRightRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 5) (caseY.get 6)
      bandSecondRightRightRows = bandSecondRightRightSummary := by
  s4_check_equality

private theorem bandSecondRightRightChecked :
    replaySummaryWithSharedEntries (caseY.get 5) (caseY.get 6)
      bandSecondRightRightRows = bandSecondRightRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondRightRightCheckedIntegerRows

private theorem bandSecondRightCombined :
    bandSecondRightLeftSummary.combine bandSecondRightRightSummary = bandSecondRightSummary := by
  s4_check_equality

private theorem bandSecondRightChecked :
    replaySummaryWithSharedEntries (caseY.get 5) (caseY.get 6)
      bandSecondRightRows = bandSecondRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandSecondRightRows = .node bandSecondRightLeftRows bandSecondRightRightRows)
      bandSecondRightLeftChecked bandSecondRightRightChecked bandSecondRightCombined

private theorem bandSecondCombined :
    bandSecondLeftSummary.combine bandSecondRightSummary = bandSecondSummary := by
  s4_check_equality

private theorem bandSecondChecked :
    replaySummaryWithSharedEntries (caseY.get 5) (caseY.get 6)
      bandSecondRows = bandSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandSecondRows = .node bandSecondLeftRows bandSecondRightRows)
      bandSecondLeftChecked bandSecondRightChecked bandSecondCombined

private theorem bandCombinedSummary :
    bandFirstSummary.combine bandSecondSummary = rightSecondSummary := by
  s4_check_equality

private theorem rightSecondSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 5) (caseY.get 6)
      rightSecondRows = rightSecondSummary := by
  exact replaySummaryWithSharedEntries_of_children
    (rfl : rightSecondRows = .node bandFirstRows bandSecondRows)
    bandFirstChecked bandSecondChecked bandCombinedSummary

private theorem rightSecondReplay :
    replaySummaryWithCachedRows (caseY.get 5) (caseY.get 6)
      rightSecondRows = rightSecondSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries rightSecondSharedReplay

private theorem rightCombinedSummary :
    rightFirstSummary.combine rightSecondSummary = rightSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 5) (caseY.get 6) rightRows = rightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : rightRows = .node rightFirstRows rightSecondRows)
      rightFirstReplay rightSecondReplay rightCombinedSummary

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 5) (caseY.get 6)
      case05Rows3 = case05Summary3 := by
  as_aux_lemma =>
    exact (congrArg₂ PackedSummary.combine leftReplay rightReplay).trans (by rfl)

private theorem certificateReplay :
    SummaryValid 256 params.box case05Build case05Rows3 case05Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 5) (caseY.get 6)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case05Rows3.sumNat (leafCost 256 params.box.nv case05Build) = case05Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case05Rows3.sumInt (leafRhs case05Build) = case05Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case05Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case05Build Row.pos) =
      case05Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case05Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case05Build Row.neg) =
      case05Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case05Summary3Checked :
    SummaryValid 256 params.box case05Build case05Rows3 case05Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
