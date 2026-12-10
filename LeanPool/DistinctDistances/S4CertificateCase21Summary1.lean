/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase21Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 1 of certificate case 21
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 1 of case 21. -/
noncomputable def case21Summary1 : PackedSummary := s4_summary% 21, case21Rows1

private noncomputable def case21Rows1LeftRows : WTree Tag :=
  s4_subtree% case21Rows1 1 0

private noncomputable def case21Rows1RightRows : WTree Tag :=
  s4_subtree% case21Rows1 1 1

private noncomputable def case21Rows1LeftSummary : PackedSummary :=
  s4_summary% 21, case21Rows1LeftRows

private noncomputable def case21Rows1RightSummary : PackedSummary :=
  s4_summary% 21, case21Rows1RightRows

private theorem case21Rows1LeftChecked :
    replaySummaryWithCachedRows (caseY.get 21) (caseY.get 22)
      case21Rows1LeftRows = case21Rows1LeftSummary := by
  s4_check_equality

private theorem case21Rows1RightChecked :
    replaySummaryWithCachedRows (caseY.get 21) (caseY.get 22)
      case21Rows1RightRows = case21Rows1RightSummary := by
  s4_check_equality

private theorem case21Rows1Combined :
    case21Rows1LeftSummary.combine case21Rows1RightSummary = case21Summary1 := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 21) (caseY.get 22)
      case21Rows1 = case21Summary1 := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : case21Rows1 = .node case21Rows1LeftRows case21Rows1RightRows)
      case21Rows1LeftChecked case21Rows1RightChecked case21Rows1Combined

private theorem certificateReplay :
    SummaryValid 256 params.box case21Build case21Rows1 case21Summary1 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 21) (caseY.get 22)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case21Rows1.sumNat (leafCost 256 params.box.nv case21Build) = case21Summary1.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case21Rows1.sumInt (leafRhs case21Build) = case21Summary1.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case21Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case21Build Row.pos) =
      case21Summary1.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case21Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case21Build Row.neg) =
      case21Summary1.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case21Summary1Checked :
    SummaryValid 256 params.box case21Build case21Rows1 case21Summary1 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
