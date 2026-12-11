/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase15Data
import LeanPool.DistinctDistances.S4CertificateCachedRows
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 0 of certificate case 15
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 0 of case 15. -/
noncomputable def case15Summary0 : PackedSummary := s4_summary% 15, case15Rows0

private theorem cachedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 15) (caseY.get 16)
      case15Rows0 = case15Summary0 := by
  s4_check_equality

private theorem cachedReplay :
    replaySummaryWithCachedRows (caseY.get 15) (caseY.get 16)
      case15Rows0 = case15Summary0 := by
  as_aux_lemma =>
    exact replaySummaryWithCachedRows_of_sharedEntries
      (replaySummaryWithSharedEntries_eq_of_integerRows cachedReplayIntegerRows)

private theorem certificateReplay :
    SummaryValid 256 params.box case15Build case15Rows0 case15Summary0 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 15) (caseY.get 16)
    (by
      as_aux_lemma => exact replaySummary_eq_of_cached cachedReplay)

private theorem certificateCost :
    case15Rows0.sumNat (leafCost 256 params.box.nv case15Build) = case15Summary0.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case15Rows0.sumInt (leafRhs case15Build) = case15Summary0.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case15Rows0.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case15Build Row.pos) =
      case15Summary0.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case15Rows0.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case15Build Row.neg) =
      case15Summary0.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case15Summary0Checked :
    SummaryValid 256 params.box case15Build case15Rows0 case15Summary0 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
