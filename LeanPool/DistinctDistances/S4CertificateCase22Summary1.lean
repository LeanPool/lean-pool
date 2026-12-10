/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase22Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 1 of certificate case 22
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 1 of case 22. -/
noncomputable def case22Summary1 : PackedSummary := s4_summary% 22, case22Rows1

private noncomputable def case22Rows1LeftRows : WTree Tag :=
  s4_subtree% case22Rows1 1 0

private noncomputable def case22Rows1RightRows : WTree Tag :=
  s4_subtree% case22Rows1 1 1

private noncomputable def case22Rows1LeftSummary : PackedSummary :=
  s4_summary% 22, case22Rows1LeftRows

private noncomputable def case22Rows1RightSummary : PackedSummary :=
  s4_summary% 22, case22Rows1RightRows

private theorem case22Rows1LeftChecked :
    replaySummaryWithCachedRows (caseY.get 22) (caseY.get 23)
      case22Rows1LeftRows = case22Rows1LeftSummary := by
  s4_check_equality

private theorem case22Rows1RightChecked :
    replaySummaryWithCachedRows (caseY.get 22) (caseY.get 23)
      case22Rows1RightRows = case22Rows1RightSummary := by
  s4_check_equality

private theorem case22Rows1Combined :
    case22Rows1LeftSummary.combine case22Rows1RightSummary = case22Summary1 := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 22) (caseY.get 23)
      case22Rows1 = case22Summary1 := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : case22Rows1 = .node case22Rows1LeftRows case22Rows1RightRows)
      case22Rows1LeftChecked case22Rows1RightChecked case22Rows1Combined

private theorem certificateReplay :
    SummaryValid 256 params.box case22Build case22Rows1 case22Summary1 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 22) (caseY.get 23)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case22Rows1.sumNat (leafCost 256 params.box.nv case22Build) = case22Summary1.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case22Rows1.sumInt (leafRhs case22Build) = case22Summary1.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case22Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case22Build Row.pos) =
      case22Summary1.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case22Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case22Build Row.neg) =
      case22Summary1.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case22Summary1Checked :
    SummaryValid 256 params.box case22Build case22Rows1 case22Summary1 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
