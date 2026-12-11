/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase10Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 3 of certificate case 10
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 10. -/
noncomputable def case10Summary3 : PackedSummary := s4_summary% 10, case10Rows3

-- Check the two branches independently to bound the kernel's working memory.
private noncomputable def leftRows : WTree Tag := s4_subtree% case10Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case10Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 10, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 10, rightRows

private noncomputable def leftLeftRows : WTree Tag :=
  s4_subtree% leftRows 1 0

private noncomputable def leftRightRows : WTree Tag :=
  s4_subtree% leftRows 1 1

private noncomputable def leftLeftSummary : PackedSummary :=
  s4_summary% 10, leftLeftRows

private noncomputable def leftRightSummary : PackedSummary :=
  s4_summary% 10, leftRightRows

private theorem leftLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 10) (caseY.get 11)
      leftLeftRows = leftLeftSummary := by
  s4_check_equality

private theorem leftLeftChecked :
    replaySummaryWithCachedRows (caseY.get 10) (caseY.get 11)
      leftLeftRows = leftLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows leftLeftCheckedIntegerRows)

private theorem leftRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 10) (caseY.get 11)
      leftRightRows = leftRightSummary := by
  s4_check_equality

private theorem leftRightChecked :
    replaySummaryWithCachedRows (caseY.get 10) (caseY.get 11)
      leftRightRows = leftRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows leftRightCheckedIntegerRows)

private theorem leftCombined :
    leftLeftSummary.combine leftRightSummary = leftSummary := by
  s4_check_equality

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 10) (caseY.get 11)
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
  s4_summary% 10, rightLeftRows

private noncomputable def rightRightSummary : PackedSummary :=
  s4_summary% 10, rightRightRows

private theorem rightLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 10) (caseY.get 11)
      rightLeftRows = rightLeftSummary := by
  s4_check_equality

private theorem rightLeftChecked :
    replaySummaryWithCachedRows (caseY.get 10) (caseY.get 11)
      rightLeftRows = rightLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows rightLeftCheckedIntegerRows)

private theorem rightRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 10) (caseY.get 11)
      rightRightRows = rightRightSummary := by
  s4_check_equality

private theorem rightRightChecked :
    replaySummaryWithCachedRows (caseY.get 10) (caseY.get 11)
      rightRightRows = rightRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows rightRightCheckedIntegerRows)

private theorem rightCombined :
    rightLeftSummary.combine rightRightSummary = rightSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 10) (caseY.get 11)
      rightRows = rightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : rightRows = .node rightLeftRows rightRightRows)
      rightLeftChecked rightRightChecked rightCombined

private theorem combinedSummary : leftSummary.combine rightSummary = case10Summary3 := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 10) (caseY.get 11)
      case10Rows3 = case10Summary3 := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children (rfl : case10Rows3 = .node leftRows rightRows)
      leftReplay rightReplay combinedSummary

private theorem certificateReplay :
    SummaryValid 256 params.box case10Build case10Rows3 case10Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 10) (caseY.get 11)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case10Rows3.sumNat (leafCost 256 params.box.nv case10Build) = case10Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case10Rows3.sumInt (leafRhs case10Build) = case10Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case10Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case10Build Row.pos) =
      case10Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case10Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case10Build Row.neg) =
      case10Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case10Summary3Checked :
    SummaryValid 256 params.box case10Build case10Rows3 case10Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
