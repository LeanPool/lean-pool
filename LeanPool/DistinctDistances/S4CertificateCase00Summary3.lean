/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase00Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 3 of certificate case 0
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 0. -/
noncomputable def case00Summary3 : PackedSummary := s4_summary% 0, case00Rows3

-- Replay each quarter separately so the kernel can release memory between checks.
private noncomputable def leftRows : WTree Tag := s4_subtree% case00Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case00Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 0, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 0, rightRows

private noncomputable def leftFirstRows : WTree Tag := s4_subtree% leftRows 1 0

private noncomputable def leftSecondRows : WTree Tag := s4_subtree% leftRows 1 1

private noncomputable def leftFirstSummary : PackedSummary :=
  s4_summary% 0, leftFirstRows

private noncomputable def leftSecondSummary : PackedSummary :=
  s4_summary% 0, leftSecondRows

private theorem leftFirstSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 0) (caseY.get 1)
      leftFirstRows = leftFirstSummary := by
  s4_check_equality

private theorem leftFirstSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 0) (caseY.get 1)
      leftFirstRows = leftFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows leftFirstSharedReplayIntegerRows

private theorem leftFirstReplay :
    replaySummaryWithCachedRows (caseY.get 0) (caseY.get 1)
      leftFirstRows = leftFirstSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries leftFirstSharedReplay

private theorem leftSecondSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 0) (caseY.get 1)
      leftSecondRows = leftSecondSummary := by
  s4_check_equality

private theorem leftSecondSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 0) (caseY.get 1)
      leftSecondRows = leftSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows leftSecondSharedReplayIntegerRows

private theorem leftSecondReplay :
    replaySummaryWithCachedRows (caseY.get 0) (caseY.get 1)
      leftSecondRows = leftSecondSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries leftSecondSharedReplay

private theorem leftCombinedSummary :
    leftFirstSummary.combine leftSecondSummary = leftSummary := by
  s4_check_equality

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 0) (caseY.get 1) leftRows = leftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : leftRows = .node leftFirstRows leftSecondRows)
      leftFirstReplay leftSecondReplay leftCombinedSummary

private noncomputable def rightFirstRows : WTree Tag := s4_subtree% rightRows 1 0

private noncomputable def rightSecondRows : WTree Tag := s4_subtree% rightRows 1 1

private noncomputable def rightFirstSummary : PackedSummary :=
  s4_summary% 0, rightFirstRows

private noncomputable def rightSecondSummary : PackedSummary :=
  s4_summary% 0, rightSecondRows

private theorem rightFirstSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 0) (caseY.get 1)
      rightFirstRows = rightFirstSummary := by
  s4_check_equality

private theorem rightFirstSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 0) (caseY.get 1)
      rightFirstRows = rightFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows rightFirstSharedReplayIntegerRows

private theorem rightFirstReplay :
    replaySummaryWithCachedRows (caseY.get 0) (caseY.get 1)
      rightFirstRows = rightFirstSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries rightFirstSharedReplay

-- Check the branch containing the long band rows in smaller pieces.
private noncomputable def bandFirstRows : WTree Tag := s4_subtree% rightSecondRows 1 0

private noncomputable def bandSecondRows : WTree Tag := s4_subtree% rightSecondRows 1 1

private noncomputable def bandFirstSummary : PackedSummary := s4_summary% 0, bandFirstRows

private noncomputable def bandSecondSummary : PackedSummary := s4_summary% 0, bandSecondRows

private theorem bandFirstCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 0) (caseY.get 1)
      bandFirstRows = bandFirstSummary := by
  s4_check_equality

private theorem bandFirstChecked :
    replaySummaryWithSharedEntries (caseY.get 0) (caseY.get 1)
      bandFirstRows = bandFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandFirstCheckedIntegerRows

private noncomputable def bandSecondLeftRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 0

private noncomputable def bandSecondRightRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 1

private noncomputable def bandSecondLeftSummary : PackedSummary :=
  s4_summary% 0, bandSecondLeftRows

private noncomputable def bandSecondRightSummary : PackedSummary :=
  s4_summary% 0, bandSecondRightRows

private theorem bandSecondLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 0) (caseY.get 1)
      bandSecondLeftRows = bandSecondLeftSummary := by
  s4_check_equality

private theorem bandSecondLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 0) (caseY.get 1)
      bandSecondLeftRows = bandSecondLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondLeftCheckedIntegerRows

private noncomputable def bandSecondRightLeftRows : WTree Tag :=
  s4_subtree% bandSecondRightRows 1 0

private noncomputable def bandSecondRightRightRows : WTree Tag :=
  s4_subtree% bandSecondRightRows 1 1

private noncomputable def bandSecondRightLeftSummary : PackedSummary :=
  s4_summary% 0, bandSecondRightLeftRows

private noncomputable def bandSecondRightRightSummary : PackedSummary :=
  s4_summary% 0, bandSecondRightRightRows

private theorem bandSecondRightLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 0) (caseY.get 1)
      bandSecondRightLeftRows = bandSecondRightLeftSummary := by
  s4_check_equality

private theorem bandSecondRightLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 0) (caseY.get 1)
      bandSecondRightLeftRows = bandSecondRightLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondRightLeftCheckedIntegerRows

private theorem bandSecondRightRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 0) (caseY.get 1)
      bandSecondRightRightRows = bandSecondRightRightSummary := by
  s4_check_equality

private theorem bandSecondRightRightChecked :
    replaySummaryWithSharedEntries (caseY.get 0) (caseY.get 1)
      bandSecondRightRightRows = bandSecondRightRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondRightRightCheckedIntegerRows

private theorem bandSecondRightCombined :
    bandSecondRightLeftSummary.combine bandSecondRightRightSummary = bandSecondRightSummary := by
  s4_check_equality

private theorem bandSecondRightChecked :
    replaySummaryWithSharedEntries (caseY.get 0) (caseY.get 1)
      bandSecondRightRows = bandSecondRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandSecondRightRows = .node bandSecondRightLeftRows bandSecondRightRightRows)
      bandSecondRightLeftChecked bandSecondRightRightChecked bandSecondRightCombined

private theorem bandSecondCombined :
    bandSecondLeftSummary.combine bandSecondRightSummary = bandSecondSummary := by
  s4_check_equality

private theorem bandSecondChecked :
    replaySummaryWithSharedEntries (caseY.get 0) (caseY.get 1)
      bandSecondRows = bandSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandSecondRows = .node bandSecondLeftRows bandSecondRightRows)
      bandSecondLeftChecked bandSecondRightChecked bandSecondCombined

private theorem bandCombinedSummary :
    bandFirstSummary.combine bandSecondSummary = rightSecondSummary := by
  s4_check_equality

private theorem rightSecondSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 0) (caseY.get 1)
      rightSecondRows = rightSecondSummary := by
  exact replaySummaryWithSharedEntries_of_children
    (rfl : rightSecondRows = .node bandFirstRows bandSecondRows)
    bandFirstChecked bandSecondChecked bandCombinedSummary

private theorem rightSecondReplay :
    replaySummaryWithCachedRows (caseY.get 0) (caseY.get 1)
      rightSecondRows = rightSecondSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries rightSecondSharedReplay

private theorem rightCombinedSummary :
    rightFirstSummary.combine rightSecondSummary = rightSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 0) (caseY.get 1) rightRows = rightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : rightRows = .node rightFirstRows rightSecondRows)
      rightFirstReplay rightSecondReplay rightCombinedSummary

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 0) (caseY.get 1)
      case00Rows3 = case00Summary3 := by
  as_aux_lemma =>
    exact (congrArg₂ PackedSummary.combine leftReplay rightReplay).trans (by rfl)

private theorem certificateReplay :
    SummaryValid 256 params.box case00Build case00Rows3 case00Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 0) (caseY.get 1)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case00Rows3.sumNat (leafCost 256 params.box.nv case00Build) = case00Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case00Rows3.sumInt (leafRhs case00Build) = case00Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case00Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case00Build Row.pos) =
      case00Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case00Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case00Build Row.neg) =
      case00Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case00Summary3Checked :
    SummaryValid 256 params.box case00Build case00Rows3 case00Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
