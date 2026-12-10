/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase12Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 3 of certificate case 12
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 12. -/
noncomputable def case12Summary3 : PackedSummary := s4_summary% 12, case12Rows3

-- Check the branch containing the long band rows in smaller pieces.
private noncomputable def bandFirstRows : WTree Tag := s4_subtree% case12Rows3 1 0

private noncomputable def bandSecondRows : WTree Tag := s4_subtree% case12Rows3 1 1

private noncomputable def bandFirstSummary : PackedSummary := s4_summary% 12, bandFirstRows

private noncomputable def bandSecondSummary : PackedSummary := s4_summary% 12, bandSecondRows

private theorem bandFirstChecked :
    replaySummaryWithSharedEntries (caseY.get 12) (caseY.get 13)
      bandFirstRows = bandFirstSummary := by
  s4_check_equality

private noncomputable def bandSecondLeftRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 0

private noncomputable def bandSecondRightRows : WTree Tag :=
  s4_subtree% bandSecondRows 1 1

private noncomputable def bandSecondLeftSummary : PackedSummary :=
  s4_summary% 12, bandSecondLeftRows

private noncomputable def bandSecondRightSummary : PackedSummary :=
  s4_summary% 12, bandSecondRightRows

private noncomputable def bandSecondLeftLeftRows : WTree Tag :=
  s4_subtree% bandSecondLeftRows 1 0

private noncomputable def bandSecondLeftRightRows : WTree Tag :=
  s4_subtree% bandSecondLeftRows 1 1

private noncomputable def bandSecondLeftLeftSummary : PackedSummary :=
  s4_summary% 12, bandSecondLeftLeftRows

private noncomputable def bandSecondLeftRightSummary : PackedSummary :=
  s4_summary% 12, bandSecondLeftRightRows

private theorem bandSecondLeftLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 12) (caseY.get 13)
      bandSecondLeftLeftRows = bandSecondLeftLeftSummary := by
  s4_check_equality

private theorem bandSecondLeftRightChecked :
    replaySummaryWithSharedEntries (caseY.get 12) (caseY.get 13)
      bandSecondLeftRightRows = bandSecondLeftRightSummary := by
  s4_check_equality

private theorem bandSecondLeftCombined :
    bandSecondLeftLeftSummary.combine bandSecondLeftRightSummary = bandSecondLeftSummary := by
  s4_check_equality

private theorem bandSecondLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 12) (caseY.get 13)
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
  s4_summary% 12, bandSecondRightLeftRows

private noncomputable def bandSecondRightRightSummary : PackedSummary :=
  s4_summary% 12, bandSecondRightRightRows

private theorem bandSecondRightLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 12) (caseY.get 13)
      bandSecondRightLeftRows = bandSecondRightLeftSummary := by
  s4_check_equality

private theorem bandSecondRightRightChecked :
    replaySummaryWithSharedEntries (caseY.get 12) (caseY.get 13)
      bandSecondRightRightRows = bandSecondRightRightSummary := by
  s4_check_equality

private theorem bandSecondRightCombined :
    bandSecondRightLeftSummary.combine bandSecondRightRightSummary = bandSecondRightSummary := by
  s4_check_equality

private theorem bandSecondRightChecked :
    replaySummaryWithSharedEntries (caseY.get 12) (caseY.get 13)
      bandSecondRightRows = bandSecondRightSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandSecondRightRows = .node bandSecondRightLeftRows bandSecondRightRightRows)
      bandSecondRightLeftChecked bandSecondRightRightChecked bandSecondRightCombined

private theorem bandSecondCombined :
    bandSecondLeftSummary.combine bandSecondRightSummary = bandSecondSummary := by
  s4_check_equality

private theorem bandSecondChecked :
    replaySummaryWithSharedEntries (caseY.get 12) (caseY.get 13)
      bandSecondRows = bandSecondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : bandSecondRows = .node bandSecondLeftRows bandSecondRightRows)
      bandSecondLeftChecked bandSecondRightChecked bandSecondCombined

private theorem bandCombinedSummary :
    bandFirstSummary.combine bandSecondSummary = case12Summary3 := by
  s4_check_equality

private theorem sharedReplay :
    replaySummaryWithSharedEntries (caseY.get 12) (caseY.get 13)
      case12Rows3 = case12Summary3 := by
  exact replaySummaryWithSharedEntries_of_children
    (rfl : case12Rows3 = .node bandFirstRows bandSecondRows)
    bandFirstChecked bandSecondChecked bandCombinedSummary

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 12) (caseY.get 13)
      case12Rows3 = case12Summary3 := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries sharedReplay

private theorem certificateReplay :
    SummaryValid 256 params.box case12Build case12Rows3 case12Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 12) (caseY.get 13)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case12Rows3.sumNat (leafCost 256 params.box.nv case12Build) = case12Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case12Rows3.sumInt (leafRhs case12Build) = case12Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case12Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case12Build Row.pos) =
      case12Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case12Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case12Build Row.neg) =
      case12Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case12Summary3Checked :
    SummaryValid 256 params.box case12Build case12Rows3 case12Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
