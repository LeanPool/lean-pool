/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase28Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 1 of certificate case 28
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 1 of case 28. -/
noncomputable def case28Summary1 : PackedSummary := s4_summary% 28, case28Rows1

private noncomputable def case28Rows1LeftRows : WTree Tag :=
  s4_subtree% case28Rows1 1 0

private noncomputable def case28Rows1RightRows : WTree Tag :=
  s4_subtree% case28Rows1 1 1

private noncomputable def case28Rows1LeftSummary : PackedSummary :=
  s4_summary% 28, case28Rows1LeftRows

private noncomputable def case28Rows1RightSummary : PackedSummary :=
  s4_summary% 28, case28Rows1RightRows

private theorem case28Rows1LeftChecked :
    replaySummaryWithCachedRows (caseY.get 28) (caseY.get 29)
      case28Rows1LeftRows = case28Rows1LeftSummary := by
  s4_check_equality

private theorem case28Rows1RightChecked :
    replaySummaryWithCachedRows (caseY.get 28) (caseY.get 29)
      case28Rows1RightRows = case28Rows1RightSummary := by
  s4_check_equality

private theorem case28Rows1Combined :
    case28Rows1LeftSummary.combine case28Rows1RightSummary = case28Summary1 := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 28) (caseY.get 29)
      case28Rows1 = case28Summary1 := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : case28Rows1 = .node case28Rows1LeftRows case28Rows1RightRows)
      case28Rows1LeftChecked case28Rows1RightChecked case28Rows1Combined

private theorem certificateReplay :
    SummaryValid 256 params.box case28Build case28Rows1 case28Summary1 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 28) (caseY.get 29)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case28Rows1.sumNat (leafCost 256 params.box.nv case28Build) = case28Summary1.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case28Rows1.sumInt (leafRhs case28Build) = case28Summary1.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case28Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case28Build Row.pos) =
      case28Summary1.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case28Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case28Build Row.neg) =
      case28Summary1.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case28Summary1Checked :
    SummaryValid 256 params.box case28Build case28Rows1 case28Summary1 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
