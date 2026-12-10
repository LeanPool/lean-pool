/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase19Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 1 of certificate case 19
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 1 of case 19. -/
noncomputable def case19Summary1 : PackedSummary := s4_summary% 19, case19Rows1

private noncomputable def case19Rows1LeftRows : WTree Tag :=
  s4_subtree% case19Rows1 1 0

private noncomputable def case19Rows1RightRows : WTree Tag :=
  s4_subtree% case19Rows1 1 1

private noncomputable def case19Rows1LeftSummary : PackedSummary :=
  s4_summary% 19, case19Rows1LeftRows

private noncomputable def case19Rows1RightSummary : PackedSummary :=
  s4_summary% 19, case19Rows1RightRows

private theorem case19Rows1LeftChecked :
    replaySummaryWithCachedRows (caseY.get 19) (caseY.get 20)
      case19Rows1LeftRows = case19Rows1LeftSummary := by
  s4_check_equality

private theorem case19Rows1RightChecked :
    replaySummaryWithCachedRows (caseY.get 19) (caseY.get 20)
      case19Rows1RightRows = case19Rows1RightSummary := by
  s4_check_equality

private theorem case19Rows1Combined :
    case19Rows1LeftSummary.combine case19Rows1RightSummary = case19Summary1 := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 19) (caseY.get 20)
      case19Rows1 = case19Summary1 := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_children
      (rfl : case19Rows1 = .node case19Rows1LeftRows case19Rows1RightRows)
      case19Rows1LeftChecked case19Rows1RightChecked case19Rows1Combined

private theorem certificateReplay :
    SummaryValid 256 params.box case19Build case19Rows1 case19Summary1 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 19) (caseY.get 20)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case19Rows1.sumNat (leafCost 256 params.box.nv case19Build) = case19Summary1.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case19Rows1.sumInt (leafRhs case19Build) = case19Summary1.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case19Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case19Build Row.pos) =
      case19Summary1.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case19Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case19Build Row.neg) =
      case19Summary1.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case19Summary1Checked :
    SummaryValid 256 params.box case19Build case19Rows1 case19Summary1 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
