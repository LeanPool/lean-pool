/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase08Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 3 of certificate case 8
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 8. -/
noncomputable def case08Summary3 : PackedSummary := s4_summary% 8, case08Rows3

-- Replay each half separately so the kernel can release memory between checks.
private noncomputable def leftRows : WTree Tag := s4_subtree% case08Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case08Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 8, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 8, rightRows

private theorem leftSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 8) (caseY.get 9)
      leftRows = leftSummary := by
  s4_check_equality

private theorem leftSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 8) (caseY.get 9) leftRows = leftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows leftSharedReplayIntegerRows

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 8) (caseY.get 9) leftRows = leftSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries leftSharedReplay

private noncomputable def rightSharedFirstRows : WTree Tag := s4_subtree% rightRows 1 0

private noncomputable def rightSharedSecondRows : WTree Tag := s4_subtree% rightRows 1 1

private noncomputable def rightSharedFirstSummary : PackedSummary :=
  s4_summary% 8, rightSharedFirstRows

private noncomputable def rightSharedSecondSummary : PackedSummary :=
  s4_summary% 8, rightSharedSecondRows

private theorem rightSharedFirstCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 8) (caseY.get 9)
      rightSharedFirstRows = rightSharedFirstSummary := by
  s4_check_equality

private theorem rightSharedFirstChecked :
    replaySummaryWithSharedEntries (caseY.get 8) (caseY.get 9)
      rightSharedFirstRows = rightSharedFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows rightSharedFirstCheckedIntegerRows

private noncomputable def bandLeftRows : WTree Tag :=
  s4_subtree% rightSharedSecondRows 1 0

private noncomputable def bandRightRows : WTree Tag :=
  s4_subtree% rightSharedSecondRows 1 1

private noncomputable def bandLeftSummary : PackedSummary :=
  s4_summary% 8, bandLeftRows

private noncomputable def bandRightSummary : PackedSummary :=
  s4_summary% 8, bandRightRows

private noncomputable def bandLeftLeftRows : WTree Tag :=
  s4_subtree% bandLeftRows 1 0

private noncomputable def bandLeftRightRows : WTree Tag :=
  s4_subtree% bandLeftRows 1 1

private noncomputable def bandLeftLeftSummary : PackedSummary :=
  s4_summary% 8, bandLeftLeftRows

private noncomputable def bandLeftRightSummary : PackedSummary :=
  s4_summary% 8, bandLeftRightRows

private theorem bandLeftLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 8) (caseY.get 9)
      bandLeftLeftRows = bandLeftLeftSummary := by
  s4_check_equality

private theorem bandLeftLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 8) (caseY.get 9)
      bandLeftLeftRows = bandLeftLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandLeftLeftCheckedIntegerRows

private theorem bandLeftRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 8) (caseY.get 9)
      bandLeftRightRows = bandLeftRightSummary := by
  s4_check_equality

private theorem bandLeftRightChecked :
    replaySummaryWithSharedEntries (caseY.get 8) (caseY.get 9)
      bandLeftRightRows = bandLeftRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandLeftRightCheckedIntegerRows

private theorem bandLeftCombined :
    bandLeftLeftSummary.combine bandLeftRightSummary = bandLeftSummary := by
  s4_check_equality

private theorem bandLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 8) (caseY.get 9)
      bandLeftRows = bandLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandLeftRows = .node bandLeftLeftRows bandLeftRightRows)
      bandLeftLeftChecked bandLeftRightChecked bandLeftCombined

private noncomputable def bandRightLeftRows : WTree Tag :=
  s4_subtree% bandRightRows 1 0

private noncomputable def bandRightRightRows : WTree Tag :=
  s4_subtree% bandRightRows 1 1

private noncomputable def bandRightLeftSummary : PackedSummary :=
  s4_summary% 8, bandRightLeftRows

private noncomputable def bandRightRightSummary : PackedSummary :=
  s4_summary% 8, bandRightRightRows

private theorem bandRightLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 8) (caseY.get 9)
      bandRightLeftRows = bandRightLeftSummary := by
  s4_check_equality

private theorem bandRightLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 8) (caseY.get 9)
      bandRightLeftRows = bandRightLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandRightLeftCheckedIntegerRows

private noncomputable def bandReplayLeftRows : WTree Tag :=
  s4_subtree% bandRightRightRows 1 0

private noncomputable def bandReplayRightRows : WTree Tag :=
  s4_subtree% bandRightRightRows 1 1

private noncomputable def bandReplayLeftSummary : PackedSummary :=
  s4_summary% 8, bandReplayLeftRows

private noncomputable def bandReplayRightSummary : PackedSummary :=
  s4_summary% 8, bandReplayRightRows

private theorem bandReplayLeftIntegerReplay :
    replaySharedIntegerRows (caseY.get 8) (caseY.get 9)
      bandReplayLeftRows = bandReplayLeftSummary := by
  s4_check_equality

private theorem bandReplayRightIntegerReplay :
    replaySharedIntegerRows (caseY.get 8) (caseY.get 9)
      bandReplayRightRows = bandReplayRightSummary := by
  s4_check_equality

private theorem bandReplayIntegerReplayCombined :
    bandReplayLeftSummary.combine bandReplayRightSummary = bandRightRightSummary := by
  s4_check_equality

private theorem bandRightRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 8) (caseY.get 9)
      bandRightRightRows = bandRightRightSummary := by
  as_aux_lemma =>
    exact replaySharedIntegerRows_of_children
      (rfl : bandRightRightRows = .node bandReplayLeftRows bandReplayRightRows)
      bandReplayLeftIntegerReplay bandReplayRightIntegerReplay bandReplayIntegerReplayCombined

private theorem bandRightRightChecked :
    replaySummaryWithSharedEntries (caseY.get 8) (caseY.get 9)
      bandRightRightRows = bandRightRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandRightRightCheckedIntegerRows

private theorem bandRightCombined :
    bandRightLeftSummary.combine bandRightRightSummary = bandRightSummary := by
  s4_check_equality

private theorem bandRightChecked :
    replaySummaryWithSharedEntries (caseY.get 8) (caseY.get 9)
      bandRightRows = bandRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandRightRows = .node bandRightLeftRows bandRightRightRows)
      bandRightLeftChecked bandRightRightChecked bandRightCombined

private theorem rightSharedSecondCombined :
    bandLeftSummary.combine bandRightSummary = rightSharedSecondSummary := by
  s4_check_equality

private theorem rightSharedSecondChecked :
    replaySummaryWithSharedEntries (caseY.get 8) (caseY.get 9)
      rightSharedSecondRows = rightSharedSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : rightSharedSecondRows = .node bandLeftRows bandRightRows)
      bandLeftChecked bandRightChecked rightSharedSecondCombined

private theorem rightSharedCombinedSummary :
    rightSharedFirstSummary.combine rightSharedSecondSummary = rightSummary := by
  s4_check_equality

private theorem rightSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 8) (caseY.get 9) rightRows = rightSummary := by
  exact replaySummaryWithSharedEntries_of_children
    (rfl : rightRows = .node rightSharedFirstRows rightSharedSecondRows)
    rightSharedFirstChecked rightSharedSecondChecked rightSharedCombinedSummary

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 8) (caseY.get 9) rightRows = rightSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries rightSharedReplay

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 8) (caseY.get 9)
      case08Rows3 = case08Summary3 := by
  as_aux_lemma =>
    exact (congrArg₂ PackedSummary.combine leftReplay rightReplay).trans (by rfl)

private theorem certificateReplay :
    SummaryValid 256 params.box case08Build case08Rows3 case08Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 8) (caseY.get 9)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case08Rows3.sumNat (leafCost 256 params.box.nv case08Build) = case08Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case08Rows3.sumInt (leafRhs case08Build) = case08Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case08Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case08Build Row.pos) =
      case08Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case08Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case08Build Row.neg) =
      case08Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case08Summary3Checked :
    SummaryValid 256 params.box case08Build case08Rows3 case08Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
