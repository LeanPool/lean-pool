/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase14Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 1 of certificate case 14
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 1 of case 14. -/
noncomputable def case14Summary1 : PackedSummary := s4_summary% 14, case14Rows1

-- Check the two branches independently to bound the kernel's working memory.
private noncomputable def leftRows : WTree Tag := s4_subtree% case14Rows1 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case14Rows1 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 14, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 14, rightRows

private theorem leftReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 14) (caseY.get 15)
      leftRows = leftSummary := by
  s4_check_equality

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 14) (caseY.get 15)
      leftRows = leftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows leftReplayIntegerRows)

private noncomputable def rightLeftRows : WTree Tag :=
  s4_subtree% rightRows 1 0

private noncomputable def rightRightRows : WTree Tag :=
  s4_subtree% rightRows 1 1

private noncomputable def rightLeftSummary : PackedSummary :=
  s4_summary% 14, rightLeftRows

private noncomputable def rightRightSummary : PackedSummary :=
  s4_summary% 14, rightRightRows

private theorem rightLeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 14) (caseY.get 15)
      rightLeftRows = rightLeftSummary := by
  s4_check_equality

private theorem rightLeftChecked :
    replaySummaryWithCachedRows (caseY.get 14) (caseY.get 15)
      rightLeftRows = rightLeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows rightLeftCheckedIntegerRows)

private theorem rightRightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 14) (caseY.get 15)
      rightRightRows = rightRightSummary := by
  s4_check_equality

private theorem rightRightChecked :
    replaySummaryWithCachedRows (caseY.get 14) (caseY.get 15)
      rightRightRows = rightRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows rightRightCheckedIntegerRows)

private theorem rightCombined :
    rightLeftSummary.combine rightRightSummary = rightSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 14) (caseY.get 15)
      rightRows = rightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : rightRows = .node rightLeftRows rightRightRows)
      rightLeftChecked rightRightChecked rightCombined

private theorem combinedSummary : leftSummary.combine rightSummary = case14Summary1 := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 14) (caseY.get 15)
      case14Rows1 = case14Summary1 := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children (rfl : case14Rows1 = .node leftRows rightRows)
      leftReplay rightReplay combinedSummary

private theorem certificateReplay :
    SummaryValid 256 params.box case14Build case14Rows1 case14Summary1 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 14) (caseY.get 15)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case14Rows1.sumNat (leafCost 256 params.box.nv case14Build) = case14Summary1.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case14Rows1.sumInt (leafRhs case14Build) = case14Summary1.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case14Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case14Build Row.pos) =
      case14Summary1.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case14Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case14Build Row.neg) =
      case14Summary1.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case14Summary1Checked :
    SummaryValid 256 params.box case14Build case14Rows1 case14Summary1 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
