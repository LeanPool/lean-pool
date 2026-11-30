/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase00Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 3 of certificate case 0
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 0. -/
noncomputable def case00Summary3 : PackedSummary := s4_summary% 0, case00Rows3

-- Replay each half separately so the kernel can release memory between checks.
private noncomputable def leftRows : WTree Tag := s4_subtree% case00Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case00Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 0, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 0, rightRows

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 0) (caseY.get 1) leftRows = leftSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 0) (caseY.get 1) rightRows = rightSummary := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 0) (caseY.get 1)
      case00Rows3 = case00Summary3 := by
  as_aux_lemma =>
    exact (congrArg₂ PackedSummary.combine leftReplay rightReplay).trans (by rfl)

private theorem certificateReplay :
    SummaryValid 256 params.box case00Build case00Rows3 case00Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 0) (caseY.get 1)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case00Rows3.sumNat (leafCost 256 params.box.nv case00Build) = case00Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case00Rows3.sumInt (leafRhs case00Build) = case00Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case00Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case00Build Row.pos) =
      case00Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case00Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case00Build Row.neg) =
      case00Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case00Summary3Checked :
    SummaryValid 256 params.box case00Build case00Rows3 case00Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
