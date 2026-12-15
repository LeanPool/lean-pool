/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase15Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 1 of certificate case 15
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 1 of case 15. -/
noncomputable def case15Summary1 : PackedSummary := s4_summary% 15, case15Rows1

-- Check the two branches independently to bound the kernel's working memory.
private noncomputable def leftRows : WTree Tag := s4_subtree% case15Rows1 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case15Rows1 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 15, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 15, rightRows

private theorem leftReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 15) (caseY.get 16)
      leftRows = leftSummary := by
  s4_check_equality

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 15) (caseY.get 16)
      leftRows = leftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows leftReplayIntegerRows)

private theorem rightReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 15) (caseY.get 16)
      rightRows = rightSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 15) (caseY.get 16)
      rightRows = rightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows rightReplayIntegerRows)

private theorem combinedSummary : leftSummary.combine rightSummary = case15Summary1 := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 15) (caseY.get 16)
      case15Rows1 = case15Summary1 := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children (rfl : case15Rows1 = .node leftRows rightRows)
      leftReplay rightReplay combinedSummary

private theorem certificateReplay :
    SummaryValid 256 params.box case15Build case15Rows1 case15Summary1 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 15) (caseY.get 16)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case15Rows1.sumNat (leafCost 256 params.box.nv case15Build) = case15Summary1.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case15Rows1.sumInt (leafRhs case15Build) = case15Summary1.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case15Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case15Build Row.pos) =
      case15Summary1.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case15Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case15Build Row.neg) =
      case15Summary1.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case15Summary1Checked :
    SummaryValid 256 params.box case15Build case15Rows1 case15Summary1 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
