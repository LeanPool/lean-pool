/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase07Data
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 3 of certificate case 7
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 7. -/
noncomputable def case07Summary3 : PackedSummary := s4_summary% 7, case07Rows3

-- Replay each half separately so the kernel can release memory between checks.
private noncomputable def leftRows : WTree Tag := s4_subtree% case07Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case07Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 7, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 7, rightRows

private theorem leftReplay :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8))
      leftRows = leftSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8))
      rightRows = rightSummary := by
  s4_check_equality

private theorem rowsSplit : case07Rows3 = .node leftRows rightRows := rfl

private theorem replayNode (build : Tag → Option Row) (left right : WTree Tag) :
    replaySummary 256 params.box build (.node left right) =
      (replaySummary 256 params.box build left).combine
        (replaySummary 256 params.box build right) := rfl

private theorem combinedSummary :
    leftSummary.combine rightSummary = case07Summary3 := by
  s4_check_equality

private theorem splitReplay :
    replaySummary 256 params.box
      (buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8)) case07Rows3 =
      case07Summary3 := by
  let build := buildIntWithSharedDenominator params (caseY.get 7) (caseY.get 8)
  calc
    replaySummary 256 params.box build case07Rows3 =
        replaySummary 256 params.box build (.node leftRows rightRows) :=
      congrArg (replaySummary 256 params.box build) rowsSplit
    _ = (replaySummary 256 params.box build leftRows).combine
        (replaySummary 256 params.box build rightRows) := replayNode build leftRows rightRows
    _ = leftSummary.combine rightSummary := congrArg₂ PackedSummary.combine leftReplay rightReplay
    _ = case07Summary3 := combinedSummary

private theorem certificateReplay :
    SummaryValid 256 params.box case07Build case07Rows3 case07Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 7) (caseY.get 8)
    (by as_aux_lemma => exact splitReplay)

private theorem certificateCost :
    case07Rows3.sumNat (leafCost 256 params.box.nv case07Build) = case07Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case07Rows3.sumInt (leafRhs case07Build) = case07Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case07Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case07Build Row.pos) =
      case07Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case07Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case07Build Row.neg) =
      case07Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case07Summary3Checked :
    SummaryValid 256 params.box case07Build case07Rows3 case07Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
