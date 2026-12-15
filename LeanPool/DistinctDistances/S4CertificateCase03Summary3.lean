/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase03Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 3 of certificate case 3
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 3. -/
noncomputable def case03Summary3 : PackedSummary := s4_summary% 3, case03Rows3

-- Replay each half separately so the kernel can release memory between checks.
private noncomputable def leftRows : WTree Tag := s4_subtree% case03Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case03Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 3, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 3, rightRows

private theorem leftSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 3) (caseY.get 4)
      leftRows = leftSummary := by
  s4_check_equality

private theorem leftSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 3) (caseY.get 4) leftRows = leftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows leftSharedReplayIntegerRows

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 3) (caseY.get 4) leftRows = leftSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries leftSharedReplay

-- Check the branch containing the long band rows in smaller pieces.
private noncomputable def bandFirstRows : WTree Tag := s4_subtree% rightRows 1 0

private noncomputable def bandSecondRows : WTree Tag := s4_subtree% rightRows 1 1

private noncomputable def bandFirstSummary : PackedSummary := s4_summary% 3, bandFirstRows

private noncomputable def bandSecondSummary : PackedSummary := s4_summary% 3, bandSecondRows

private theorem bandFirstCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 3) (caseY.get 4)
      bandFirstRows = bandFirstSummary := by
  s4_check_equality

private theorem bandFirstChecked :
    replaySummaryWithSharedEntries (caseY.get 3) (caseY.get 4)
      bandFirstRows = bandFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandFirstCheckedIntegerRows

private noncomputable def bandSecondLeftRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 0

private noncomputable def bandSecondRightRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 1

private noncomputable def bandSecondLeftSummary : PackedSummary :=
  s4_summary% 3, bandSecondLeftRows

private noncomputable def bandSecondRightSummary : PackedSummary :=
  s4_summary% 3, bandSecondRightRows

private theorem bandSecondLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 3) (caseY.get 4)
      bandSecondLeftRows = bandSecondLeftSummary := by
  s4_check_equality

private theorem bandSecondLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 3) (caseY.get 4)
      bandSecondLeftRows = bandSecondLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondLeftCheckedIntegerRows

private noncomputable def bandReplayLeftRows : WTree Tag :=
  s4_subtree% bandSecondRightRows 1 0

private noncomputable def bandReplayRightRows : WTree Tag :=
  s4_subtree% bandSecondRightRows 1 1

private noncomputable def bandReplayLeftSummary : PackedSummary :=
  s4_summary% 3, bandReplayLeftRows

private noncomputable def bandReplayRightSummary : PackedSummary :=
  s4_summary% 3, bandReplayRightRows

private theorem bandReplayLeftIntegerReplay :
    replaySharedIntegerRows (caseY.get 3) (caseY.get 4)
      bandReplayLeftRows = bandReplayLeftSummary := by
  s4_check_equality

private noncomputable def bandTailLeftRows : WTree Tag :=
  s4_subtree% bandReplayRightRows 1 0

private noncomputable def bandTailRightRows : WTree Tag :=
  s4_subtree% bandReplayRightRows 1 1

private noncomputable def bandTailLeftSummary : PackedSummary :=
  s4_summary% 3, bandTailLeftRows

private noncomputable def bandTailRightSummary : PackedSummary :=
  s4_summary% 3, bandTailRightRows

private theorem bandTailLeftIntegerReplay :
    replaySharedIntegerRows (caseY.get 3) (caseY.get 4)
      bandTailLeftRows = bandTailLeftSummary := by
  s4_check_equality

private theorem bandTailRightIntegerReplay :
    replaySharedIntegerRows (caseY.get 3) (caseY.get 4)
      bandTailRightRows = bandTailRightSummary := by
  s4_check_equality

private theorem bandTailIntegerReplayCombined :
    bandTailLeftSummary.combine bandTailRightSummary = bandReplayRightSummary := by
  s4_check_equality

private theorem bandReplayRightIntegerReplay :
    replaySharedIntegerRows (caseY.get 3) (caseY.get 4)
      bandReplayRightRows = bandReplayRightSummary := by
  as_aux_lemma =>
    exact replaySharedIntegerRows_of_children
      (rfl : bandReplayRightRows = .node bandTailLeftRows bandTailRightRows)
      bandTailLeftIntegerReplay bandTailRightIntegerReplay bandTailIntegerReplayCombined

private theorem bandReplayIntegerReplayCombined :
    bandReplayLeftSummary.combine bandReplayRightSummary = bandSecondRightSummary := by
  s4_check_equality

private theorem bandSecondRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 3) (caseY.get 4)
      bandSecondRightRows = bandSecondRightSummary := by
  as_aux_lemma =>
    exact replaySharedIntegerRows_of_children
      (rfl : bandSecondRightRows = .node bandReplayLeftRows bandReplayRightRows)
      bandReplayLeftIntegerReplay bandReplayRightIntegerReplay bandReplayIntegerReplayCombined

private theorem bandSecondRightChecked :
    replaySummaryWithSharedEntries (caseY.get 3) (caseY.get 4)
      bandSecondRightRows = bandSecondRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondRightCheckedIntegerRows

private theorem bandSecondCombined :
    bandSecondLeftSummary.combine bandSecondRightSummary = bandSecondSummary := by
  s4_check_equality

private theorem bandSecondChecked :
    replaySummaryWithSharedEntries (caseY.get 3) (caseY.get 4)
      bandSecondRows = bandSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandSecondRows = .node bandSecondLeftRows bandSecondRightRows)
      bandSecondLeftChecked bandSecondRightChecked bandSecondCombined

private theorem bandCombinedSummary :
    bandFirstSummary.combine bandSecondSummary = rightSummary := by
  s4_check_equality

private theorem rightSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 3) (caseY.get 4) rightRows = rightSummary := by
  exact replaySummaryWithSharedEntries_of_children
    (rfl : rightRows = .node bandFirstRows bandSecondRows)
    bandFirstChecked bandSecondChecked bandCombinedSummary

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 3) (caseY.get 4) rightRows = rightSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries rightSharedReplay

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 3) (caseY.get 4)
      case03Rows3 = case03Summary3 := by
  as_aux_lemma =>
    exact (congrArg₂ PackedSummary.combine leftReplay rightReplay).trans (by rfl)

private theorem certificateReplay :
    SummaryValid 256 params.box case03Build case03Rows3 case03Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 3) (caseY.get 4)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case03Rows3.sumNat (leafCost 256 params.box.nv case03Build) = case03Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case03Rows3.sumInt (leafRhs case03Build) = case03Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case03Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case03Build Row.pos) =
      case03Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case03Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case03Build Row.neg) =
      case03Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case03Summary3Checked :
    SummaryValid 256 params.box case03Build case03Rows3 case03Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
