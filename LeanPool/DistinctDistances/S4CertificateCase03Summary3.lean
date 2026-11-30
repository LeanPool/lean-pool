/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase03Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep

/-!
# Subtree 3 of certificate case 3
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 3 of case 3. -/
noncomputable def case03Summary3 : PackedSummary := s4_summary% 3, case03Rows3

-- Replay each half separately so the kernel can release memory between checks.
private noncomputable def leftRows : WTree Tag := s4_subtree% case03Rows3 1 0

private noncomputable def rightRows : WTree Tag := s4_subtree% case03Rows3 1 1

private noncomputable def leftSummary : PackedSummary := s4_summary% 3, leftRows

private noncomputable def rightSummary : PackedSummary := s4_summary% 3, rightRows

private theorem leftReplay :
    replaySummaryWithCachedRows (caseY.get 3) (caseY.get 4) leftRows = leftSummary := by
  s4_check_equality

private theorem rightReplay :
    replaySummaryWithCachedRows (caseY.get 3) (caseY.get 4) rightRows = rightSummary := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 3) (caseY.get 4)
      case03Rows3 = case03Summary3 := by
  as_aux_lemma =>
    exact (congrArg₂ PackedSummary.combine leftReplay rightReplay).trans (by rfl)

private theorem certificateReplay :
    SummaryValid 256 params.box case03Build case03Rows3 case03Summary3 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 3) (caseY.get 4)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case03Rows3.sumNat (leafCost 256 params.box.nv case03Build) = case03Summary3.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case03Rows3.sumInt (leafRhs case03Build) = case03Summary3.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case03Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case03Build Row.pos) =
      case03Summary3.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case03Rows3.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case03Build Row.neg) =
      case03Summary3.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case03Summary3Checked :
    SummaryValid 256 params.box case03Build case03Rows3 case03Summary3 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
