/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase16Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 1 of certificate case 16
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 1 of case 16. -/
noncomputable def case16Summary1 : PackedSummary := s4_summary% 16, case16Rows1

private noncomputable def case16Rows1LeftRows : WTree Tag :=
  s4_subtree% case16Rows1 1 0

private noncomputable def case16Rows1RightRows : WTree Tag :=
  s4_subtree% case16Rows1 1 1

private noncomputable def case16Rows1LeftSummary : PackedSummary :=
  s4_summary% 16, case16Rows1LeftRows

private noncomputable def case16Rows1RightSummary : PackedSummary :=
  s4_summary% 16, case16Rows1RightRows

private theorem case16Rows1LeftChecked :
    replaySummaryWithSharedEntries (caseY.get 16) (caseY.get 17)
      case16Rows1LeftRows = case16Rows1LeftSummary := by
  s4_check_equality

private noncomputable def case16Rows1RightLeftRows : WTree Tag :=
  s4_subtree% case16Rows1RightRows 1 0

private noncomputable def case16Rows1RightRightRows : WTree Tag :=
  s4_subtree% case16Rows1RightRows 1 1

private noncomputable def case16Rows1RightLeftSummary : PackedSummary :=
  s4_summary% 16, case16Rows1RightLeftRows

private noncomputable def case16Rows1RightRightSummary : PackedSummary :=
  s4_summary% 16, case16Rows1RightRightRows

private theorem case16Rows1RightLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 16) (caseY.get 17)
      case16Rows1RightLeftRows = case16Rows1RightLeftSummary := by
  s4_check_equality

private theorem case16Rows1RightRightChecked :
    replaySummaryWithSharedEntries (caseY.get 16) (caseY.get 17)
      case16Rows1RightRightRows = case16Rows1RightRightSummary := by
  s4_check_equality

private theorem case16Rows1RightCombined :
    case16Rows1RightLeftSummary.combine case16Rows1RightRightSummary = case16Rows1RightSummary := by
  s4_check_equality

private theorem case16Rows1RightChecked :
    replaySummaryWithSharedEntries (caseY.get 16) (caseY.get 17)
      case16Rows1RightRows = case16Rows1RightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : case16Rows1RightRows = .node case16Rows1RightLeftRows case16Rows1RightRightRows)
      case16Rows1RightLeftChecked case16Rows1RightRightChecked case16Rows1RightCombined

private theorem case16Rows1Combined :
    case16Rows1LeftSummary.combine case16Rows1RightSummary = case16Summary1 := by
  s4_check_equality

private theorem sharedReplay :
    replaySummaryWithSharedEntries (caseY.get 16) (caseY.get 17)
      case16Rows1 = case16Summary1 := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : case16Rows1 = .node case16Rows1LeftRows case16Rows1RightRows)
      case16Rows1LeftChecked case16Rows1RightChecked case16Rows1Combined

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 16) (caseY.get 17)
      case16Rows1 = case16Summary1 := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries sharedReplay

private theorem certificateReplay :
    SummaryValid 256 params.box case16Build case16Rows1 case16Summary1 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 16) (caseY.get 17)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case16Rows1.sumNat (leafCost 256 params.box.nv case16Build) = case16Summary1.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case16Rows1.sumInt (leafRhs case16Build) = case16Summary1.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case16Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case16Build Row.pos) =
      case16Summary1.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case16Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case16Build Row.neg) =
      case16Summary1.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case16Summary1Checked :
    SummaryValid 256 params.box case16Build case16Rows1 case16Summary1 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
