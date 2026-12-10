/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase11Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 3 of certificate case 11
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 11. -/
noncomputable def case11Summary3 : PackedSummary := s4_summary% 11, case11Rows3

private noncomputable def firstRows : WTree Tag := s4_subtree% case11Rows3 1 0

private noncomputable def secondRows : WTree Tag := s4_subtree% case11Rows3 1 1

private noncomputable def firstSummary : PackedSummary := s4_summary% 11, firstRows

private noncomputable def secondSummary : PackedSummary := s4_summary% 11, secondRows

private noncomputable def firstLeftRows : WTree Tag :=
  s4_subtree% firstRows 1 0

private noncomputable def firstRightRows : WTree Tag :=
  s4_subtree% firstRows 1 1

private noncomputable def firstLeftSummary : PackedSummary :=
  s4_summary% 11, firstLeftRows

private noncomputable def firstRightSummary : PackedSummary :=
  s4_summary% 11, firstRightRows

private theorem firstLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 11) (caseY.get 12)
      firstLeftRows = firstLeftSummary := by
  s4_check_equality

private theorem firstRightChecked :
    replaySummaryWithSharedEntries (caseY.get 11) (caseY.get 12)
      firstRightRows = firstRightSummary := by
  s4_check_equality

private theorem firstCombined :
    firstLeftSummary.combine firstRightSummary = firstSummary := by
  s4_check_equality

private theorem firstChecked :
    replaySummaryWithSharedEntries (caseY.get 11) (caseY.get 12)
      firstRows = firstSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : firstRows = .node firstLeftRows firstRightRows)
      firstLeftChecked firstRightChecked firstCombined

private noncomputable def secondLeftRows : WTree Tag :=
  s4_subtree% secondRows 1 0

private noncomputable def secondRightRows : WTree Tag :=
  s4_subtree% secondRows 1 1

private noncomputable def secondLeftSummary : PackedSummary :=
  s4_summary% 11, secondLeftRows

private noncomputable def secondRightSummary : PackedSummary :=
  s4_summary% 11, secondRightRows

private theorem secondLeftChecked :
    replaySummaryWithSharedEntries (caseY.get 11) (caseY.get 12)
      secondLeftRows = secondLeftSummary := by
  s4_check_equality

private theorem secondRightChecked :
    replaySummaryWithSharedEntries (caseY.get 11) (caseY.get 12)
      secondRightRows = secondRightSummary := by
  s4_check_equality

private theorem secondCombined :
    secondLeftSummary.combine secondRightSummary = secondSummary := by
  s4_check_equality

private theorem secondChecked :
    replaySummaryWithSharedEntries (caseY.get 11) (caseY.get 12)
      secondRows = secondSummary := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_of_children
      (rfl : secondRows = .node secondLeftRows secondRightRows)
      secondLeftChecked secondRightChecked secondCombined

private theorem combinedSharedSummary : firstSummary.combine secondSummary = case11Summary3 := by
  s4_check_equality

private theorem sharedReplay :
    replaySummaryWithSharedEntries (caseY.get 11) (caseY.get 12)
      case11Rows3 = case11Summary3 := by
  exact replaySummaryWithSharedEntries_of_children
    (rfl : case11Rows3 = .node firstRows secondRows)
    firstChecked secondChecked combinedSharedSummary

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 11) (caseY.get 12)
      case11Rows3 = case11Summary3 := by
  as_aux_lemma => exact replaySummaryWithCachedRows_of_sharedEntries sharedReplay

private theorem certificateReplay :
    SummaryValid 256 params.box case11Build case11Rows3 case11Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 11) (caseY.get 12)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case11Rows3.sumNat (leafCost 256 params.box.nv case11Build) = case11Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case11Rows3.sumInt (leafRhs case11Build) = case11Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case11Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case11Build Row.pos) =
      case11Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case11Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case11Build Row.neg) =
      case11Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case11Summary3Checked :
    SummaryValid 256 params.box case11Build case11Rows3 case11Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
