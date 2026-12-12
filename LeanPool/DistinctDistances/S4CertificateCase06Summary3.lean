/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase06Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 3 of certificate case 6
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 6. -/
noncomputable def case06Summary3 : PackedSummary := s4_summary% 6, case06Rows3

-- Replay each quarter separately so the kernel can release memory between checks.
private noncomputable def leftRows : WTree Tag := s4_subtree% case06Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case06Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 6, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 6, rightRows

private noncomputable def leftFirstRows : WTree Tag := s4_subtree% leftRows 1 0

private noncomputable def leftSecondRows : WTree Tag := s4_subtree% leftRows 1 1

private noncomputable def leftFirstSummary : PackedSummary :=
  s4_summary% 6, leftFirstRows

private noncomputable def leftSecondSummary : PackedSummary :=
  s4_summary% 6, leftSecondRows

private theorem leftFirstSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 6) (caseY.get 7)
      leftFirstRows = leftFirstSummary := by
  s4_check_equality

private theorem leftFirstSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 6) (caseY.get 7)
      leftFirstRows = leftFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows leftFirstSharedReplayIntegerRows

private theorem leftFirstReplay :
    replaySummaryWithCachedRows (caseY.get 6) (caseY.get 7)
      leftFirstRows = leftFirstSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries leftFirstSharedReplay

private theorem leftSecondSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 6) (caseY.get 7)
      leftSecondRows = leftSecondSummary := by
  s4_check_equality

private theorem leftSecondSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 6) (caseY.get 7)
      leftSecondRows = leftSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows leftSecondSharedReplayIntegerRows

private theorem leftSecondReplay :
    replaySummaryWithCachedRows (caseY.get 6) (caseY.get 7)
      leftSecondRows = leftSecondSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries leftSecondSharedReplay

private theorem leftCombinedSummary :
    leftFirstSummary.combine leftSecondSummary = leftSummary := by
  s4_check_equality

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 6) (caseY.get 7) leftRows = leftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : leftRows = .node leftFirstRows leftSecondRows)
      leftFirstReplay leftSecondReplay leftCombinedSummary

private noncomputable def rightFirstRows : WTree Tag := s4_subtree% rightRows 1 0

private noncomputable def rightSecondRows : WTree Tag := s4_subtree% rightRows 1 1

private noncomputable def rightFirstSummary : PackedSummary :=
  s4_summary% 6, rightFirstRows

private noncomputable def rightSecondSummary : PackedSummary :=
  s4_summary% 6, rightSecondRows

private theorem rightFirstSharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 6) (caseY.get 7)
      rightFirstRows = rightFirstSummary := by
  s4_check_equality

private theorem rightFirstSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 6) (caseY.get 7)
      rightFirstRows = rightFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows rightFirstSharedReplayIntegerRows

private theorem rightFirstReplay :
    replaySummaryWithCachedRows (caseY.get 6) (caseY.get 7)
      rightFirstRows = rightFirstSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries rightFirstSharedReplay

-- Check the branch containing the long band rows in smaller pieces.
private noncomputable def bandFirstRows : WTree Tag := s4_subtree% rightSecondRows 1 0

private noncomputable def bandSecondRows : WTree Tag := s4_subtree% rightSecondRows 1 1

private noncomputable def bandFirstSummary : PackedSummary := s4_summary% 6, bandFirstRows

private noncomputable def bandSecondSummary : PackedSummary := s4_summary% 6, bandSecondRows

private theorem bandFirstCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 6) (caseY.get 7)
      bandFirstRows = bandFirstSummary := by
  s4_check_equality

private theorem bandFirstChecked :
    replaySummaryWithSharedEntries (caseY.get 6) (caseY.get 7)
      bandFirstRows = bandFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows bandFirstCheckedIntegerRows

-- Check the branch containing the long band rows in smaller pieces.
private noncomputable def tailFirstRows : WTree Tag := s4_subtree% bandSecondRows 1 0

private noncomputable def tailSecondRows : WTree Tag := s4_subtree% bandSecondRows 1 1

private noncomputable def tailFirstSummary : PackedSummary := s4_summary% 6, tailFirstRows

private noncomputable def tailSecondSummary : PackedSummary := s4_summary% 6, tailSecondRows

private theorem tailFirstCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 6) (caseY.get 7)
      tailFirstRows = tailFirstSummary := by
  s4_check_equality

private theorem tailFirstChecked :
    replaySummaryWithSharedEntries (caseY.get 6) (caseY.get 7)
      tailFirstRows = tailFirstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows tailFirstCheckedIntegerRows

private noncomputable def tailSecondLeftRows : WTree Tag :=
  s4_subtree% tailSecondRows 1 0

private noncomputable def tailSecondRightRows : WTree Tag :=
  s4_subtree% tailSecondRows 1 1

private noncomputable def tailSecondLeftSummary : PackedSummary :=
  s4_summary% 6, tailSecondLeftRows

private noncomputable def tailSecondRightSummary : PackedSummary :=
  s4_summary% 6, tailSecondRightRows

private theorem tailSecondLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 6) (caseY.get 7)
      tailSecondLeftRows = tailSecondLeftSummary := by
  s4_check_equality

private theorem tailSecondLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 6) (caseY.get 7)
      tailSecondLeftRows = tailSecondLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows tailSecondLeftCheckedIntegerRows

private theorem tailSecondRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 6) (caseY.get 7)
      tailSecondRightRows = tailSecondRightSummary := by
  s4_check_equality

private theorem tailSecondRightChecked :
    replaySummaryWithSharedEntries (caseY.get 6) (caseY.get 7)
      tailSecondRightRows = tailSecondRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows tailSecondRightCheckedIntegerRows

private theorem tailSecondCombined :
    tailSecondLeftSummary.combine tailSecondRightSummary = tailSecondSummary := by
  s4_check_equality

private theorem tailSecondChecked :
    replaySummaryWithSharedEntries (caseY.get 6) (caseY.get 7)
      tailSecondRows = tailSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : tailSecondRows = .node tailSecondLeftRows tailSecondRightRows)
      tailSecondLeftChecked tailSecondRightChecked tailSecondCombined

private theorem tailCombinedSummary :
    tailFirstSummary.combine tailSecondSummary = bandSecondSummary := by
  s4_check_equality

private theorem bandSecondChecked :
    replaySummaryWithSharedEntries (caseY.get 6) (caseY.get 7)
      bandSecondRows = bandSecondSummary := by
  exact replaySummaryWithSharedEntries_of_children
    (rfl : bandSecondRows = .node tailFirstRows tailSecondRows)
    tailFirstChecked tailSecondChecked tailCombinedSummary

private theorem bandCombinedSummary :
    bandFirstSummary.combine bandSecondSummary = rightSecondSummary := by
  s4_check_equality

private theorem rightSecondSharedReplay :
    replaySummaryWithSharedEntries (caseY.get 6) (caseY.get 7)
      rightSecondRows = rightSecondSummary := by
  exact replaySummaryWithSharedEntries_of_children
    (rfl : rightSecondRows = .node bandFirstRows bandSecondRows)
    bandFirstChecked bandSecondChecked bandCombinedSummary

private theorem rightSecondReplay :
    replaySummaryWithCachedRows (caseY.get 6) (caseY.get 7)
      rightSecondRows = rightSecondSummary := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries rightSecondSharedReplay

private theorem rightCombinedSummary :
    rightFirstSummary.combine rightSecondSummary = rightSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 6) (caseY.get 7) rightRows = rightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : rightRows = .node rightFirstRows rightSecondRows)
      rightFirstReplay rightSecondReplay rightCombinedSummary

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 6) (caseY.get 7)
      case06Rows3 = case06Summary3 := by
  as_aux_lemma =>
    exact (congrArg₂ PackedSummary.combine leftReplay rightReplay).trans (by rfl)

private theorem certificateReplay :
    SummaryValid 256 params.box case06Build case06Rows3 case06Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 6) (caseY.get 7)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case06Rows3.sumNat (leafCost 256 params.box.nv case06Build) = case06Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case06Rows3.sumInt (leafRhs case06Build) = case06Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case06Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case06Build Row.pos) =
      case06Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case06Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case06Build Row.neg) =
      case06Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case06Summary3Checked :
    SummaryValid 256 params.box case06Build case06Rows3 case06Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
