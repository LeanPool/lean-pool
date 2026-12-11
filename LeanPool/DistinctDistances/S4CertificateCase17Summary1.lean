/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase17Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 1 of certificate case 17
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 1 of case 17. -/
noncomputable def case17Summary1 : PackedSummary := s4_summary% 17, case17Rows1

private noncomputable def case17Rows1LeftRows : WTree Tag :=
  s4_subtree% case17Rows1 1 0

private noncomputable def case17Rows1RightRows : WTree Tag :=
  s4_subtree% case17Rows1 1 1

private noncomputable def case17Rows1LeftSummary : PackedSummary :=
  s4_summary% 17, case17Rows1LeftRows

private noncomputable def case17Rows1RightSummary : PackedSummary :=
  s4_summary% 17, case17Rows1RightRows

private theorem case17Rows1LeftCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 17) (caseY.get 18)
      case17Rows1LeftRows = case17Rows1LeftSummary := by
  s4_check_equality

private theorem case17Rows1LeftChecked :
    replaySummaryWithSharedEntries (caseY.get 17) (caseY.get 18)
      case17Rows1LeftRows = case17Rows1LeftSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows case17Rows1LeftCheckedIntegerRows

private theorem case17Rows1RightCheckedIntegerRows :
    replaySharedIntegerRows (caseY.get 17) (caseY.get 18)
      case17Rows1RightRows = case17Rows1RightSummary := by
  s4_check_equality

private theorem case17Rows1RightChecked :
    replaySummaryWithSharedEntries (caseY.get 17) (caseY.get 18)
      case17Rows1RightRows = case17Rows1RightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows case17Rows1RightCheckedIntegerRows

private theorem case17Rows1Combined :
    case17Rows1LeftSummary.combine case17Rows1RightSummary = case17Summary1 := by
  s4_check_equality

private theorem sharedReplay :
    replaySummaryWithSharedEntries (caseY.get 17) (caseY.get 18)
      case17Rows1 = case17Summary1 := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : case17Rows1 = .node case17Rows1LeftRows case17Rows1RightRows)
      case17Rows1LeftChecked case17Rows1RightChecked case17Rows1Combined

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 17) (caseY.get 18)
      case17Rows1 = case17Summary1 := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries sharedReplay

private theorem certificateReplay :
    SummaryValid 256 params.box case17Build case17Rows1 case17Summary1 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 17) (caseY.get 18)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case17Rows1.sumNat (leafCost 256 params.box.nv case17Build) = case17Summary1.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case17Rows1.sumInt (leafRhs case17Build) = case17Summary1.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case17Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case17Build Row.pos) =
      case17Summary1.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case17Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case17Build Row.neg) =
      case17Summary1.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case17Summary1Checked :
    SummaryValid 256 params.box case17Build case17Rows1 case17Summary1 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
