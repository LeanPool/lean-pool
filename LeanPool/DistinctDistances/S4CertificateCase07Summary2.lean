/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase07Data
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 2 of certificate case 7
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 2 of case 7. -/
noncomputable def case07Summary2 : PackedSummary := s4_summary% 7, case07Rows2

-- Check each half separately to limit the kernel's working memory.
private noncomputable def subtreeLeftRows : WTree Tag :=
  s4_subtree% case07Rows2 1 0

private noncomputable def subtreeRightRows : WTree Tag :=
  s4_subtree% case07Rows2 1 1

private noncomputable def subtreeLeftSummary : PackedSummary :=
  s4_summary% 7, subtreeLeftRows

private noncomputable def subtreeRightSummary : PackedSummary :=
  s4_summary% 7, subtreeRightRows

private theorem subtreeLeftChecked :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8))
      subtreeLeftRows = subtreeLeftSummary := by
  s4_check_equality

private theorem subtreeRightChecked :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8))
      subtreeRightRows = subtreeRightSummary := by
  s4_check_equality

private theorem subtreeCombined :
    subtreeLeftSummary.combine subtreeRightSummary = case07Summary2 := by
  s4_check_equality

private theorem certificateReplay :
    SummaryValid 256 params.box case07Build case07Rows2 case07Summary2 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 7) (caseY.get 8)
    (by
      as_aux_lemma =>
        exact replaySummary_of_children
          (rfl : case07Rows2 = .node subtreeLeftRows subtreeRightRows)
          subtreeLeftChecked subtreeRightChecked subtreeCombined)

private theorem certificateCost :
    case07Rows2.sumNat (leafCost 256 params.box.nv case07Build) = case07Summary2.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case07Rows2.sumInt (leafRhs case07Build) = case07Summary2.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case07Rows2.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case07Build Row.pos) =
      case07Summary2.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case07Rows2.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case07Build Row.neg) =
      case07Summary2.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case07Summary2Checked :
    SummaryValid 256 params.box case07Build case07Rows2 case07Summary2 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
