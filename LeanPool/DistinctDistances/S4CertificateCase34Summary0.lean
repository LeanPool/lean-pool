/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase34Data
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 0 of certificate case 34
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 0 of case 34. -/
noncomputable def case34Summary0 : PackedSummary := s4_summary% 34, case34Rows0

private theorem integerReplay :
    replayIntegerRows (caseY.get 34) (caseY.get 35)
      case34Rows0 = case34Summary0 := by
  s4_check_equality

private theorem certificateReplay :
    SummaryValid 256 params.box case34Build case34Rows0 case34Summary0 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 34) (caseY.get 35)
    (by as_aux_lemma => exact replaySummary_eq_of_integerRows integerReplay)

private theorem certificateCost :
    case34Rows0.sumNat (leafCost 256 params.box.nv case34Build) = case34Summary0.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case34Rows0.sumInt (leafRhs case34Build) = case34Summary0.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case34Rows0.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case34Build Row.pos) =
      case34Summary0.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case34Rows0.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case34Build Row.neg) =
      case34Summary0.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case34Summary0Checked :
    SummaryValid 256 params.box case34Build case34Rows0 case34Summary0 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
