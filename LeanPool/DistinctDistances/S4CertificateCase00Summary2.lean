/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase00Data
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 2 of certificate case 0
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 2 of case 0. -/
noncomputable def case00Summary2 : PackedSummary := s4_summary% 0, case00Rows2

-- Check each half separately to limit the kernel's working memory.
private noncomputable def subtreeLeftRows : WTree Tag :=
  s4_subtree% case00Rows2 1 0

private noncomputable def subtreeRightRows : WTree Tag :=
  s4_subtree% case00Rows2 1 1

private noncomputable def subtreeLeftSummary : PackedSummary :=
  s4_summary% 0, subtreeLeftRows

private noncomputable def subtreeRightSummary : PackedSummary :=
  s4_summary% 0, subtreeRightRows

private theorem subtreeLeftChecked :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 0) (caseY.get 1))
      subtreeLeftRows = subtreeLeftSummary := by
  s4_check_equality

private theorem subtreeRightChecked :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 0) (caseY.get 1))
      subtreeRightRows = subtreeRightSummary := by
  s4_check_equality

private theorem subtreeCombined :
    subtreeLeftSummary.combine subtreeRightSummary = case00Summary2 := by
  s4_check_equality

private theorem certificateReplay :
    SummaryValid 256 params.box case00Build case00Rows2 case00Summary2 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 0) (caseY.get 1)
    (by
      as_aux_lemma =>
        exact replaySummary_of_children
          (rfl : case00Rows2 = .node subtreeLeftRows subtreeRightRows)
          subtreeLeftChecked subtreeRightChecked subtreeCombined)

private theorem certificateCost :
    case00Rows2.sumNat (leafCost 256 params.box.nv case00Build) = case00Summary2.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case00Rows2.sumInt (leafRhs case00Build) = case00Summary2.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case00Rows2.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case00Build Row.pos) =
      case00Summary2.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case00Rows2.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case00Build Row.neg) =
      case00Summary2.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case00Summary2Checked :
    SummaryValid 256 params.box case00Build case00Rows2 case00Summary2 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
