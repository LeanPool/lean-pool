/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase00Data
import LeanPool.DistinctDistances.S4CertificateSharedEntries
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 1 of certificate case 0
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 1 of case 0. -/
noncomputable def case00Summary1 : PackedSummary := s4_summary% 0, case00Rows1

private theorem sharedReplayIntegerRows :
    replaySharedIntegerRows (caseY.get 0) (caseY.get 1)
      case00Rows1 = case00Summary1 := by
  s4_check_equality

private theorem sharedReplay :
    replaySummaryWithSharedEntries (caseY.get 0) (caseY.get 1)
      case00Rows1 = case00Summary1 := by
  as_aux_lemma =>
    exact replaySummaryWithSharedEntries_eq_of_integerRows sharedReplayIntegerRows

private theorem certificateReplay :
    SummaryValid 256 params.box case00Build case00Rows1 case00Summary1 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 0) (caseY.get 1)
    (by
      as_aux_lemma =>
        exact replaySummary_eq_of_cached
          (replaySummaryWithCachedRows_of_sharedEntries sharedReplay))

private theorem certificateCost :
    case00Rows1.sumNat (leafCost 256 params.box.nv case00Build) = case00Summary1.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case00Rows1.sumInt (leafRhs case00Build) = case00Summary1.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case00Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case00Build Row.pos) =
      case00Summary1.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case00Rows1.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case00Build Row.neg) =
      case00Summary1.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case00Summary1Checked :
    SummaryValid 256 params.box case00Build case00Rows1 case00Summary1 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
