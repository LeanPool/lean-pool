/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase04Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 3 of certificate case 4
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 4. -/
noncomputable def case04Summary3 : PackedSummary := s4_summary% 4, case04Rows3

-- Check the two branches independently to bound the kernel's working memory.
private noncomputable def leftRows : WTree Tag := s4_subtree% case04Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case04Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 4, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 4, rightRows

private noncomputable def leftLeftRows : WTree Tag :=
  s4_subtree% leftRows 1 0

private noncomputable def leftRightRows : WTree Tag :=
  s4_subtree% leftRows 1 1

private noncomputable def leftLeftSummary : PackedSummary :=
  s4_summary% 4, leftLeftRows

private noncomputable def leftRightSummary : PackedSummary :=
  s4_summary% 4, leftRightRows

private theorem leftLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 4) (caseY.get 5)
      leftLeftRows = leftLeftSummary := by
  s4_check_equality

private theorem leftLeftChecked :
    replaySummaryWithCachedRows (caseY.get 4) (caseY.get 5)
      leftLeftRows = leftLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows leftLeftCheckedIntegerRows)

private theorem leftRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 4) (caseY.get 5)
      leftRightRows = leftRightSummary := by
  s4_check_equality

private theorem leftRightChecked :
    replaySummaryWithCachedRows (caseY.get 4) (caseY.get 5)
      leftRightRows = leftRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows leftRightCheckedIntegerRows)

private theorem leftCombined :
    leftLeftSummary.combine leftRightSummary = leftSummary := by
  s4_check_equality

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 4) (caseY.get 5)
      leftRows = leftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : leftRows = .node leftLeftRows leftRightRows)
      leftLeftChecked leftRightChecked leftCombined

private noncomputable def rightLeftRows : WTree Tag :=
  s4_subtree% rightRows 1 0

private noncomputable def rightRightRows : WTree Tag :=
  s4_subtree% rightRows 1 1

private noncomputable def rightLeftSummary : PackedSummary :=
  s4_summary% 4, rightLeftRows

private noncomputable def rightRightSummary : PackedSummary :=
  s4_summary% 4, rightRightRows

private theorem rightLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 4) (caseY.get 5)
      rightLeftRows = rightLeftSummary := by
  s4_check_equality

private theorem rightLeftChecked :
    replaySummaryWithCachedRows (caseY.get 4) (caseY.get 5)
      rightLeftRows = rightLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows rightLeftCheckedIntegerRows)

private noncomputable def bandReplayLeftRows : WTree Tag :=
  s4_subtree% rightRightRows 1 0

private noncomputable def bandReplayRightRows : WTree Tag :=
  s4_subtree% rightRightRows 1 1

private noncomputable def bandReplayLeftSummary : PackedSummary :=
  s4_summary% 4, bandReplayLeftRows

private noncomputable def bandReplayRightSummary : PackedSummary :=
  s4_summary% 4, bandReplayRightRows

private theorem bandReplayLeftIntegerReplay :
    replaySharedIntegerRows (caseY.get 4) (caseY.get 5)
      bandReplayLeftRows = bandReplayLeftSummary := by
  s4_check_equality

private noncomputable def bandTailLeftRows : WTree Tag :=
  s4_subtree% bandReplayRightRows 1 0

private noncomputable def bandTailRightRows : WTree Tag :=
  s4_subtree% bandReplayRightRows 1 1

private noncomputable def bandTailLeftSummary : PackedSummary :=
  s4_summary% 4, bandTailLeftRows

private noncomputable def bandTailRightSummary : PackedSummary :=
  s4_summary% 4, bandTailRightRows

private theorem bandTailLeftIntegerReplay :
    replaySharedIntegerRows (caseY.get 4) (caseY.get 5)
      bandTailLeftRows = bandTailLeftSummary := by
  s4_check_equality

private noncomputable def bandEndLeftRows : WTree Tag :=
  s4_subtree% bandTailRightRows 1 0

private noncomputable def bandEndRightRows : WTree Tag :=
  s4_subtree% bandTailRightRows 1 1

private noncomputable def bandEndLeftSummary : PackedSummary :=
  s4_summary% 4, bandEndLeftRows

private noncomputable def bandEndRightSummary : PackedSummary :=
  s4_summary% 4, bandEndRightRows

private theorem bandEndLeftIntegerReplay :
    replaySharedIntegerRows (caseY.get 4) (caseY.get 5)
      bandEndLeftRows = bandEndLeftSummary := by
  s4_check_equality

private theorem bandEndRightIntegerReplay :
    replaySharedIntegerRows (caseY.get 4) (caseY.get 5)
      bandEndRightRows = bandEndRightSummary := by
  s4_check_equality

private theorem bandEndIntegerReplayCombined :
    bandEndLeftSummary.combine bandEndRightSummary = bandTailRightSummary := by
  s4_check_equality

private theorem bandTailRightIntegerReplay :
    replaySharedIntegerRows (caseY.get 4) (caseY.get 5)
      bandTailRightRows = bandTailRightSummary := by
  as_aux_lemma =>
    exact replaySharedIntegerRows_of_children
      (rfl : bandTailRightRows = .node bandEndLeftRows bandEndRightRows)
      bandEndLeftIntegerReplay bandEndRightIntegerReplay bandEndIntegerReplayCombined

private theorem bandTailIntegerReplayCombined :
    bandTailLeftSummary.combine bandTailRightSummary = bandReplayRightSummary := by
  s4_check_equality

private theorem bandReplayRightIntegerReplay :
    replaySharedIntegerRows (caseY.get 4) (caseY.get 5)
      bandReplayRightRows = bandReplayRightSummary := by
  as_aux_lemma =>
    exact replaySharedIntegerRows_of_children
      (rfl : bandReplayRightRows = .node bandTailLeftRows bandTailRightRows)
      bandTailLeftIntegerReplay bandTailRightIntegerReplay bandTailIntegerReplayCombined

private theorem bandReplayIntegerReplayCombined :
    bandReplayLeftSummary.combine bandReplayRightSummary = rightRightSummary := by
  s4_check_equality

private theorem rightRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 4) (caseY.get 5)
      rightRightRows = rightRightSummary := by
  as_aux_lemma =>
    exact replaySharedIntegerRows_of_children
      (rfl : rightRightRows = .node bandReplayLeftRows bandReplayRightRows)
      bandReplayLeftIntegerReplay bandReplayRightIntegerReplay bandReplayIntegerReplayCombined

private theorem rightRightChecked :
    replaySummaryWithCachedRows (caseY.get 4) (caseY.get 5)
      rightRightRows = rightRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows rightRightCheckedIntegerRows)

private theorem rightCombined :
    rightLeftSummary.combine rightRightSummary = rightSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 4) (caseY.get 5)
      rightRows = rightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : rightRows = .node rightLeftRows rightRightRows)
      rightLeftChecked rightRightChecked rightCombined

private theorem combinedSummary : leftSummary.combine rightSummary = case04Summary3 := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 4) (caseY.get 5)
      case04Rows3 = case04Summary3 := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children (rfl : case04Rows3 = .node leftRows rightRows)
      leftReplay rightReplay combinedSummary

private theorem certificateReplay :
    SummaryValid 256 params.box case04Build case04Rows3 case04Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 4) (caseY.get 5)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case04Rows3.sumNat (leafCost 256 params.box.nv case04Build) = case04Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case04Rows3.sumInt (leafRhs case04Build) = case04Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case04Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case04Build Row.pos) =
      case04Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case04Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case04Build Row.neg) =
      case04Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case04Summary3Checked :
    SummaryValid 256 params.box case04Build case04Rows3 case04Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
