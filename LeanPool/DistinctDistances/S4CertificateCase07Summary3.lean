/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase07Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 3 of certificate case 7
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 7. -/
noncomputable def case07Summary3 : PackedSummary := s4_summary% 7, case07Rows3

-- Replay each quarter separately so the kernel can release memory between checks.
private noncomputable def leftRows : WTree Tag := s4_subtree% case07Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case07Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 7, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 7, rightRows

private noncomputable def leftFirstRows : WTree Tag := s4_subtree% leftRows 1 0

private noncomputable def leftSecondRows : WTree Tag := s4_subtree% leftRows 1 1

private noncomputable def leftFirstSummary : PackedSummary :=
  s4_summary% 7, leftFirstRows

private noncomputable def leftSecondSummary : PackedSummary :=
  s4_summary% 7, leftSecondRows

private theorem leftFirstSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 7) (caseY.get 8)
      leftFirstRows = leftFirstSummary := by
  s4_check_equality

private theorem leftFirstSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 7) (caseY.get 8)
      leftFirstRows = leftFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows leftFirstSharedReplayIntegerRows

private theorem leftFirstReplay :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8))
      leftFirstRows = leftFirstSummary := by
  as_aux_lemma =>
    exact replaySummary_eq_of_cached
      (replaySummaryWithCachedRows_of_sharedEntries leftFirstSharedReplay)

private theorem leftSecondSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 7) (caseY.get 8)
      leftSecondRows = leftSecondSummary := by
  s4_check_equality

private theorem leftSecondSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 7) (caseY.get 8)
      leftSecondRows = leftSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows leftSecondSharedReplayIntegerRows

private theorem leftSecondReplay :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8))
      leftSecondRows = leftSecondSummary := by
  as_aux_lemma =>
    exact replaySummary_eq_of_cached
      (replaySummaryWithCachedRows_of_sharedEntries leftSecondSharedReplay)

private theorem leftCombinedSummary :
    leftFirstSummary.combine leftSecondSummary = leftSummary := by
  s4_check_equality

private theorem leftReplay :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8))
      leftRows = leftSummary := by
  as_aux_lemma =>
    exact replaySummary_of_children
      (rfl : leftRows = .node leftFirstRows leftSecondRows)
      leftFirstReplay leftSecondReplay leftCombinedSummary

private noncomputable def rightFirstRows : WTree Tag := s4_subtree% rightRows 1 0

private noncomputable def rightSecondRows : WTree Tag := s4_subtree% rightRows 1 1

private noncomputable def rightFirstSummary : PackedSummary :=
  s4_summary% 7, rightFirstRows

private noncomputable def rightSecondSummary : PackedSummary :=
  s4_summary% 7, rightSecondRows

private theorem rightFirstSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 7) (caseY.get 8)
      rightFirstRows = rightFirstSummary := by
  s4_check_equality

private theorem rightFirstSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 7) (caseY.get 8)
      rightFirstRows = rightFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows rightFirstSharedReplayIntegerRows

private theorem rightFirstReplay :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8))
      rightFirstRows = rightFirstSummary := by
  as_aux_lemma =>
    exact replaySummary_eq_of_cached
      (replaySummaryWithCachedRows_of_sharedEntries rightFirstSharedReplay)

-- Check the branch containing the long band rows in smaller pieces.
private noncomputable def bandFirstRows : WTree Tag := s4_subtree% rightSecondRows 1 0

private noncomputable def bandSecondRows : WTree Tag := s4_subtree% rightSecondRows 1 1

private noncomputable def bandFirstSummary : PackedSummary := s4_summary% 7, bandFirstRows

private noncomputable def bandSecondSummary : PackedSummary := s4_summary% 7, bandSecondRows

private theorem bandFirstCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 7) (caseY.get 8)
      bandFirstRows = bandFirstSummary := by
  s4_check_equality

private theorem bandFirstChecked :
    replaySummaryWithSharedEntries (caseY.get 7) (caseY.get 8)
      bandFirstRows = bandFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandFirstCheckedIntegerRows

private noncomputable def bandSecondLeftRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 0

private noncomputable def bandSecondRightRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 1

private noncomputable def bandSecondLeftSummary : PackedSummary :=
  s4_summary% 7, bandSecondLeftRows

private noncomputable def bandSecondRightSummary : PackedSummary :=
  s4_summary% 7, bandSecondRightRows

private theorem bandSecondLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 7) (caseY.get 8)
      bandSecondLeftRows = bandSecondLeftSummary := by
  s4_check_equality

private theorem bandSecondLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 7) (caseY.get 8)
      bandSecondLeftRows = bandSecondLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondLeftCheckedIntegerRows

private noncomputable def bandReplayLeftRows : WTree Tag :=
  s4_subtree% bandSecondRightRows 1 0

private noncomputable def bandReplayRightRows : WTree Tag :=
  s4_subtree% bandSecondRightRows 1 1

private noncomputable def bandReplayLeftSummary : PackedSummary :=
  s4_summary% 7, bandReplayLeftRows

private noncomputable def bandReplayRightSummary : PackedSummary :=
  s4_summary% 7, bandReplayRightRows

private theorem bandReplayLeftIntegerReplay :
    replaySharedIntegerRows (caseY.get 7) (caseY.get 8)
      bandReplayLeftRows = bandReplayLeftSummary := by
  s4_check_equality

private theorem bandReplayRightIntegerReplay :
    replaySharedIntegerRows (caseY.get 7) (caseY.get 8)
      bandReplayRightRows = bandReplayRightSummary := by
  s4_check_equality

private theorem bandReplayIntegerReplayCombined :
    bandReplayLeftSummary.combine bandReplayRightSummary = bandSecondRightSummary := by
  s4_check_equality

private theorem bandSecondRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 7) (caseY.get 8)
      bandSecondRightRows = bandSecondRightSummary := by
  as_aux_lemma =>
    exact replaySharedIntegerRows_of_children
      (rfl : bandSecondRightRows = .node bandReplayLeftRows bandReplayRightRows)
      bandReplayLeftIntegerReplay bandReplayRightIntegerReplay bandReplayIntegerReplayCombined

private theorem bandSecondRightChecked :
    replaySummaryWithSharedEntries (caseY.get 7) (caseY.get 8)
      bandSecondRightRows = bandSecondRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandSecondRightCheckedIntegerRows

private theorem bandSecondCombined :
    bandSecondLeftSummary.combine bandSecondRightSummary = bandSecondSummary := by
  s4_check_equality

private theorem bandSecondChecked :
    replaySummaryWithSharedEntries (caseY.get 7) (caseY.get 8)
      bandSecondRows = bandSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandSecondRows = .node bandSecondLeftRows bandSecondRightRows)
      bandSecondLeftChecked bandSecondRightChecked bandSecondCombined

private theorem bandCombinedSummary :
    bandFirstSummary.combine bandSecondSummary = rightSecondSummary := by
  s4_check_equality

private theorem rightSecondSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 7) (caseY.get 8)
      rightSecondRows = rightSecondSummary := by
  exact replaySummaryWithSharedEntries_of_children
    (rfl : rightSecondRows = .node bandFirstRows bandSecondRows)
    bandFirstChecked bandSecondChecked bandCombinedSummary

private theorem rightSecondReplay :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8))
      rightSecondRows = rightSecondSummary := by
  as_aux_lemma =>
    exact replaySummary_eq_of_cached
      (replaySummaryWithCachedRows_of_sharedEntries rightSecondSharedReplay)

private theorem rightCombinedSummary :
    rightFirstSummary.combine rightSecondSummary = rightSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8))
      rightRows = rightSummary := by
  as_aux_lemma =>
    exact replaySummary_of_children
      (rfl : rightRows = .node rightFirstRows rightSecondRows)
      rightFirstReplay rightSecondReplay rightCombinedSummary

private theorem rowsSplit : case07Rows3 = .node leftRows rightRows := rfl

private theorem replayNode (build : Tag → Option Row) (left right : WTree Tag) :
    replaySummary 256 params.box build (.node left right) =
      (replaySummary 256 params.box build left).combine
        (replaySummary 256 params.box build right) := rfl

private theorem combinedSummary :
    leftSummary.combine rightSummary = case07Summary3 := by
  s4_check_equality

private theorem splitReplay :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8)) case07Rows3 =
      case07Summary3 := by
  let build := buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8)
  calc
    replaySummary 256 params.box build case07Rows3 =
        replaySummary 256 params.box build (.node leftRows rightRows) :=
      congrArg (replaySummary 256 params.box build) rowsSplit
    _ = (replaySummary 256 params.box build leftRows).combine
        (replaySummary 256 params.box build rightRows) := replayNode build leftRows rightRows
    _ = leftSummary.combine rightSummary := congrArg₂ PackedSummary.combine leftReplay rightReplay
    _ = case07Summary3 := combinedSummary

private theorem certificateReplay :
    SummaryValid 256 params.box case07Build case07Rows3 case07Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 7) (caseY.get 8)
    (by as_aux_lemma => exact splitReplay)

private theorem certificateCost :
    case07Rows3.sumNat (leafCost 256 params.box.nv case07Build) = case07Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case07Rows3.sumInt (leafRhs case07Build) = case07Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case07Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case07Build Row.pos) =
      case07Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case07Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case07Build Row.neg) =
      case07Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case07Summary3Checked :
    SummaryValid 256 params.box case07Build case07Rows3 case07Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
