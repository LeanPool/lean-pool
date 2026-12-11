/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase12Data
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 0 of certificate case 12
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 0 of case 12. -/
noncomputable def case12Summary0 : PackedSummary := s4_summary% 12, case12Rows0

private theorem integerReplay :
    replayIntegerRows (caseY.get 12) (caseY.get 13)
      case12Rows0 = case12Summary0 := by
  s4_check_equality

private theorem certificateReplay :
    SummaryValid 256 params.box case12Build case12Rows0 case12Summary0 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 12) (caseY.get 13)
    (by as_aux_lemma => exact replaySummary_eq_of_integerRows integerReplay)

private theorem certificateCost :
    case12Rows0.sumNat (leafCost 256 params.box.nv case12Build) = case12Summary0.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case12Rows0.sumInt (leafRhs case12Build) = case12Summary0.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case12Rows0.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case12Build Row.pos) =
      case12Summary0.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case12Rows0.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case12Build Row.neg) =
      case12Summary0.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case12Summary0Checked :
    SummaryValid 256 params.box case12Build case12Rows0 case12Summary0 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
