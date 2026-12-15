/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase03Data
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 2 of certificate case 3
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 2 of case 3. -/
noncomputable def case03Summary2 : PackedSummary := s4_summary% 3, case03Rows2

-- Check each half separately to limit the kernel's working memory.
private noncomputable def subtreeLeftRows : WTree Tag :=
  s4_subtree% case03Rows2 1 0

private noncomputable def subtreeRightRows : WTree Tag :=
  s4_subtree% case03Rows2 1 1

private noncomputable def subtreeLeftSummary : PackedSummary :=
  s4_summary% 3, subtreeLeftRows

private noncomputable def subtreeRightSummary : PackedSummary :=
  s4_summary% 3, subtreeRightRows

private theorem subtreeLeftChecked :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 3) (caseY.get 4))
      subtreeLeftRows = subtreeLeftSummary := by
  s4_check_equality

private theorem subtreeRightChecked :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 3) (caseY.get 4))
      subtreeRightRows = subtreeRightSummary := by
  s4_check_equality

private theorem subtreeCombined :
    subtreeLeftSummary.combine subtreeRightSummary = case03Summary2 := by
  s4_check_equality

private theorem certificateReplay :
    SummaryValid 256 params.box case03Build case03Rows2 case03Summary2 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 3) (caseY.get 4)
    (by
      as_aux_lemma =>
        exact replaySummary_of_children
          (rfl : case03Rows2 = .node subtreeLeftRows subtreeRightRows)
          subtreeLeftChecked subtreeRightChecked subtreeCombined)

private theorem certificateCost :
    case03Rows2.sumNat (leafCost 256 params.box.nv case03Build) = case03Summary2.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case03Rows2.sumInt (leafRhs case03Build) = case03Summary2.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case03Rows2.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case03Build Row.pos) =
      case03Summary2.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case03Rows2.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case03Build Row.neg) =
      case03Summary2.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case03Summary2Checked :
    SummaryValid 256 params.box case03Build case03Rows2 case03Summary2 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
