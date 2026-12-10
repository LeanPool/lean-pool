/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase25Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 1 of certificate case 25
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 1 of case 25. -/
noncomputable def case25Summary1 : PackedSummary := s4_summary% 25, case25Rows1

private noncomputable def case25Rows1LeftRows : WTree Tag :=
  s4_subtree% case25Rows1 1 0

private noncomputable def case25Rows1RightRows : WTree Tag :=
  s4_subtree% case25Rows1 1 1

private noncomputable def case25Rows1LeftSummary : PackedSummary :=
  s4_summary% 25, case25Rows1LeftRows

private noncomputable def case25Rows1RightSummary : PackedSummary :=
  s4_summary% 25, case25Rows1RightRows

private theorem case25Rows1LeftChecked :
    replaySummaryWithCachedRows (caseY.get 25) (caseY.get 26)
      case25Rows1LeftRows = case25Rows1LeftSummary := by
  s4_check_equality

private theorem case25Rows1RightChecked :
    replaySummaryWithCachedRows (caseY.get 25) (caseY.get 26)
      case25Rows1RightRows = case25Rows1RightSummary := by
  s4_check_equality

private theorem case25Rows1Combined :
    case25Rows1LeftSummary.combine case25Rows1RightSummary = case25Summary1 := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 25) (caseY.get 26)
      case25Rows1 = case25Summary1 := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : case25Rows1 = .node case25Rows1LeftRows case25Rows1RightRows)
      case25Rows1LeftChecked case25Rows1RightChecked case25Rows1Combined

private theorem certificateReplay :
    SummaryValid 256 params.box case25Build case25Rows1 case25Summary1 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 25) (caseY.get 26)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case25Rows1.sumNat (leafCost 256 params.box.nv case25Build) = case25Summary1.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case25Rows1.sumInt (leafRhs case25Build) = case25Summary1.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case25Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case25Build Row.pos) =
      case25Summary1.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case25Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case25Build Row.neg) =
      case25Summary1.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case25Summary1Checked :
    SummaryValid 256 params.box case25Build case25Rows1 case25Summary1 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
