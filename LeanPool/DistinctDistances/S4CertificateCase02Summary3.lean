/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase02Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 3 of certificate case 2
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 2. -/
noncomputable def case02Summary3 : PackedSummary := s4_summary% 2, case02Rows3

-- Replay each half separately so the kernel can release memory between checks.
private noncomputable def leftRows : WTree Tag := s4_subtree% case02Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case02Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 2, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 2, rightRows

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 2) (caseY.get 3) leftRows = leftSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 2) (caseY.get 3) rightRows = rightSummary := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 2) (caseY.get 3)
      case02Rows3 = case02Summary3 := by
  as_aux_lemma =>
    exact (congrArg₂ PackedSummary.combine leftReplay rightReplay).trans (by rfl)

private theorem certificateReplay :
    SummaryValid 256 params.box case02Build case02Rows3 case02Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 2) (caseY.get 3)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case02Rows3.sumNat (leafCost 256 params.box.nv case02Build) = case02Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case02Rows3.sumInt (leafRhs case02Build) = case02Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case02Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case02Build Row.pos) =
      case02Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case02Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case02Build Row.neg) =
      case02Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case02Summary3Checked :
    SummaryValid 256 params.box case02Build case02Rows3 case02Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
