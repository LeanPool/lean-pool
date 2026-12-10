/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase18Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 1 of certificate case 18
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 1 of case 18. -/
noncomputable def case18Summary1 : PackedSummary := s4_summary% 18, case18Rows1

private noncomputable def case18Rows1LeftRows : WTree Tag :=
  s4_subtree% case18Rows1 1 0

private noncomputable def case18Rows1RightRows : WTree Tag :=
  s4_subtree% case18Rows1 1 1

private noncomputable def case18Rows1LeftSummary : PackedSummary :=
  s4_summary% 18, case18Rows1LeftRows

private noncomputable def case18Rows1RightSummary : PackedSummary :=
  s4_summary% 18, case18Rows1RightRows

private theorem case18Rows1LeftChecked :
    replaySummaryWithSharedEntries (caseY.get 18) (caseY.get 19)
      case18Rows1LeftRows = case18Rows1LeftSummary := by
  s4_check_equality

private noncomputable def case18Rows1RightLeftRows : WTree Tag :=
  s4_subtree% case18Rows1RightRows 1 0

private noncomputable def case18Rows1RightRightRows : WTree Tag :=
  s4_subtree% case18Rows1RightRows 1 1

private noncomputable def case18Rows1RightLeftSummary : PackedSummary :=
  s4_summary% 18, case18Rows1RightLeftRows

private noncomputable def case18Rows1RightRightSummary : PackedSummary :=
  s4_summary% 18, case18Rows1RightRightRows

private theorem case18Rows1RightLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 18) (caseY.get 19)
      case18Rows1RightLeftRows = case18Rows1RightLeftSummary := by
  s4_check_equality

private theorem case18Rows1RightRightChecked :
    replaySummaryWithSharedEntries (caseY.get 18) (caseY.get 19)
      case18Rows1RightRightRows = case18Rows1RightRightSummary := by
  s4_check_equality

private theorem case18Rows1RightCombined :
    case18Rows1RightLeftSummary.combine case18Rows1RightRightSummary = case18Rows1RightSummary := by
  s4_check_equality

private theorem case18Rows1RightChecked :
    replaySummaryWithSharedEntries (caseY.get 18) (caseY.get 19)
      case18Rows1RightRows = case18Rows1RightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : case18Rows1RightRows = .node case18Rows1RightLeftRows case18Rows1RightRightRows)
      case18Rows1RightLeftChecked case18Rows1RightRightChecked case18Rows1RightCombined

private theorem case18Rows1Combined :
    case18Rows1LeftSummary.combine case18Rows1RightSummary = case18Summary1 := by
  s4_check_equality

private theorem sharedReplay :
    replaySummaryWithSharedEntries (caseY.get 18) (caseY.get 19)
      case18Rows1 = case18Summary1 := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : case18Rows1 = .node case18Rows1LeftRows case18Rows1RightRows)
      case18Rows1LeftChecked case18Rows1RightChecked case18Rows1Combined

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 18) (caseY.get 19)
      case18Rows1 = case18Summary1 := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries sharedReplay

private theorem certificateReplay :
    SummaryValid 256 params.box case18Build case18Rows1 case18Summary1 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 18) (caseY.get 19)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case18Rows1.sumNat (leafCost 256 params.box.nv case18Build) = case18Summary1.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case18Rows1.sumInt (leafRhs case18Build) = case18Summary1.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case18Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case18Build Row.pos) =
      case18Summary1.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case18Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case18Build Row.neg) =
      case18Summary1.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case18Summary1Checked :
    SummaryValid 256 params.box case18Build case18Rows1 case18Summary1 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
