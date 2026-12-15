/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase09Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 3 of certificate case 9
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 9. -/
noncomputable def case09Summary3 : PackedSummary := s4_summary% 9, case09Rows3

-- Replay each half separately so the kernel can release memory between checks.
private noncomputable def leftRows : WTree Tag := s4_subtree% case09Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case09Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 9, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 9, rightRows

private theorem leftSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 9) (caseY.get 10)
      leftRows = leftSummary := by
  s4_check_equality

private theorem leftSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 9) (caseY.get 10) leftRows = leftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows leftSharedReplayIntegerRows

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 9) (caseY.get 10) leftRows = leftSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries leftSharedReplay

-- Check the branch containing the long band rows in smaller pieces.
private noncomputable def bandFirstRows : WTree Tag := s4_subtree% rightRows 1 0

private noncomputable def bandSecondRows : WTree Tag := s4_subtree% rightRows 1 1

private noncomputable def bandFirstSummary : PackedSummary := s4_summary% 9, bandFirstRows

private noncomputable def bandSecondSummary : PackedSummary := s4_summary% 9, bandSecondRows

private theorem bandFirstCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 9) (caseY.get 10)
      bandFirstRows = bandFirstSummary := by
  s4_check_equality

private theorem bandFirstChecked :
    replaySummaryWithSharedEntries (caseY.get 9) (caseY.get 10)
      bandFirstRows = bandFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandFirstCheckedIntegerRows

private noncomputable def bandSecondLeftRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 0

private noncomputable def bandSecondRightRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 1

private noncomputable def bandSecondLeftSummary : PackedSummary :=
  s4_summary% 9, bandSecondLeftRows

private noncomputable def bandSecondRightSummary : PackedSummary :=
  s4_summary% 9, bandSecondRightRows

private noncomputable def bandSecondLeftLeftRows : WTree Tag :=
  s4_subtree% bandSecondLeftRows 1 0

private noncomputable def bandSecondLeftRightRows : WTree Tag :=
  s4_subtree% bandSecondLeftRows 1 1

private noncomputable def bandSecondLeftLeftSummary : PackedSummary :=
  s4_summary% 9, bandSecondLeftLeftRows

private noncomputable def bandSecondLeftRightSummary : PackedSummary :=
  s4_summary% 9, bandSecondLeftRightRows

private theorem bandSecondLeftLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 9) (caseY.get 10)
      bandSecondLeftLeftRows = bandSecondLeftLeftSummary := by
  s4_check_equality

private theorem bandSecondLeftLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 9) (caseY.get 10)
      bandSecondLeftLeftRows = bandSecondLeftLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondLeftLeftCheckedIntegerRows

private theorem bandSecondLeftRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 9) (caseY.get 10)
      bandSecondLeftRightRows = bandSecondLeftRightSummary := by
  s4_check_equality

private theorem bandSecondLeftRightChecked :
    replaySummaryWithSharedEntries (caseY.get 9) (caseY.get 10)
      bandSecondLeftRightRows = bandSecondLeftRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondLeftRightCheckedIntegerRows

private theorem bandSecondLeftCombined :
    bandSecondLeftLeftSummary.combine bandSecondLeftRightSummary = bandSecondLeftSummary := by
  s4_check_equality

private theorem bandSecondLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 9) (caseY.get 10)
      bandSecondLeftRows = bandSecondLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandSecondLeftRows = .node bandSecondLeftLeftRows bandSecondLeftRightRows)
      bandSecondLeftLeftChecked bandSecondLeftRightChecked bandSecondLeftCombined

private noncomputable def bandSecondRightLeftRows : WTree Tag :=
  s4_subtree% bandSecondRightRows 1 0

private noncomputable def bandSecondRightRightRows : WTree Tag :=
  s4_subtree% bandSecondRightRows 1 1

private noncomputable def bandSecondRightLeftSummary : PackedSummary :=
  s4_summary% 9, bandSecondRightLeftRows

private noncomputable def bandSecondRightRightSummary : PackedSummary :=
  s4_summary% 9, bandSecondRightRightRows

private theorem bandSecondRightLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 9) (caseY.get 10)
      bandSecondRightLeftRows = bandSecondRightLeftSummary := by
  s4_check_equality

private theorem bandSecondRightLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 9) (caseY.get 10)
      bandSecondRightLeftRows = bandSecondRightLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondRightLeftCheckedIntegerRows

private noncomputable def bandReplayLeftRows : WTree Tag :=
  s4_subtree% bandSecondRightRightRows 1 0

private noncomputable def bandReplayRightRows : WTree Tag :=
  s4_subtree% bandSecondRightRightRows 1 1

private noncomputable def bandReplayLeftSummary : PackedSummary :=
  s4_summary% 9, bandReplayLeftRows

private noncomputable def bandReplayRightSummary : PackedSummary :=
  s4_summary% 9, bandReplayRightRows

private theorem bandReplayLeftIntegerReplay :
    replaySharedIntegerRows (caseY.get 9) (caseY.get 10)
      bandReplayLeftRows = bandReplayLeftSummary := by
  s4_check_equality

private noncomputable def bandTailLeftRows : WTree Tag :=
  s4_subtree% bandReplayRightRows 1 0

private noncomputable def bandTailRightRows : WTree Tag :=
  s4_subtree% bandReplayRightRows 1 1

private noncomputable def bandTailLeftSummary : PackedSummary :=
  s4_summary% 9, bandTailLeftRows

private noncomputable def bandTailRightSummary : PackedSummary :=
  s4_summary% 9, bandTailRightRows

private theorem bandTailLeftIntegerReplay :
    replaySharedIntegerRows (caseY.get 9) (caseY.get 10)
      bandTailLeftRows = bandTailLeftSummary := by
  s4_check_equality

private theorem bandTailRightIntegerReplay :
    replaySharedIntegerRows (caseY.get 9) (caseY.get 10)
      bandTailRightRows = bandTailRightSummary := by
  s4_check_equality

private theorem bandTailIntegerReplayCombined :
    bandTailLeftSummary.combine bandTailRightSummary = bandReplayRightSummary := by
  s4_check_equality

private theorem bandReplayRightIntegerReplay :
    replaySharedIntegerRows (caseY.get 9) (caseY.get 10)
      bandReplayRightRows = bandReplayRightSummary := by
  as_aux_lemma =>
    exact replaySharedIntegerRows_of_children
      (rfl : bandReplayRightRows = .node bandTailLeftRows bandTailRightRows)
      bandTailLeftIntegerReplay bandTailRightIntegerReplay bandTailIntegerReplayCombined

private theorem bandReplayIntegerReplayCombined :
    bandReplayLeftSummary.combine bandReplayRightSummary = bandSecondRightRightSummary := by
  s4_check_equality

private theorem bandSecondRightRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 9) (caseY.get 10)
      bandSecondRightRightRows = bandSecondRightRightSummary := by
  as_aux_lemma =>
    exact replaySharedIntegerRows_of_children
      (rfl : bandSecondRightRightRows = .node bandReplayLeftRows bandReplayRightRows)
      bandReplayLeftIntegerReplay bandReplayRightIntegerReplay bandReplayIntegerReplayCombined

private theorem bandSecondRightRightChecked :
    replaySummaryWithSharedEntries (caseY.get 9) (caseY.get 10)
      bandSecondRightRightRows = bandSecondRightRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondRightRightCheckedIntegerRows

private theorem bandSecondRightCombined :
    bandSecondRightLeftSummary.combine bandSecondRightRightSummary = bandSecondRightSummary := by
  s4_check_equality

private theorem bandSecondRightChecked :
    replaySummaryWithSharedEntries (caseY.get 9) (caseY.get 10)
      bandSecondRightRows = bandSecondRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandSecondRightRows = .node bandSecondRightLeftRows bandSecondRightRightRows)
      bandSecondRightLeftChecked bandSecondRightRightChecked bandSecondRightCombined

private theorem bandSecondCombined :
    bandSecondLeftSummary.combine bandSecondRightSummary = bandSecondSummary := by
  s4_check_equality

private theorem bandSecondChecked :
    replaySummaryWithSharedEntries (caseY.get 9) (caseY.get 10)
      bandSecondRows = bandSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandSecondRows = .node bandSecondLeftRows bandSecondRightRows)
      bandSecondLeftChecked bandSecondRightChecked bandSecondCombined

private theorem bandCombinedSummary :
    bandFirstSummary.combine bandSecondSummary = rightSummary := by
  s4_check_equality

private theorem rightSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 9) (caseY.get 10) rightRows = rightSummary := by
  exact replaySummaryWithSharedEntries_of_children
    (rfl : rightRows = .node bandFirstRows bandSecondRows)
    bandFirstChecked bandSecondChecked bandCombinedSummary

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 9) (caseY.get 10) rightRows = rightSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries rightSharedReplay

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 9) (caseY.get 10)
      case09Rows3 = case09Summary3 := by
  as_aux_lemma =>
    exact (congrArg₂ PackedSummary.combine leftReplay rightReplay).trans (by rfl)

private theorem certificateReplay :
    SummaryValid 256 params.box case09Build case09Rows3 case09Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 9) (caseY.get 10)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case09Rows3.sumNat (leafCost 256 params.box.nv case09Build) = case09Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case09Rows3.sumInt (leafRhs case09Build) = case09Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case09Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case09Build Row.pos) =
      case09Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case09Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case09Build Row.neg) =
      case09Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case09Summary3Checked :
    SummaryValid 256 params.box case09Build case09Rows3 case09Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
