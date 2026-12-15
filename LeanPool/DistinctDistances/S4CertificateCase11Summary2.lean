/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4CertificateCase11Data
import LeanPool.DistinctDistances.S4CertificateKernelReplay -- shake: keep
import LeanPool.DistinctDistances.S4CertificateIntegerRows

/-!
# Subtree 2 of certificate case 11
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Proposed summary for subtree 2 of case 11. -/
noncomputable def case11Summary2 : PackedSummary := s4_summary% 11, case11Rows2

private theorem integerReplay :
    replayIntegerRows (caseY.get 11) (caseY.get 12)
      case11Rows2 = case11Summary2 := by
  s4_check_equality

private theorem certificateReplay :
    SummaryValid 256 params.box case11Build case11Rows2 case11Summary2 :=
  summaryValidOfSharedDenominatorReplay params (caseY.get 11) (caseY.get 12)
    (by as_aux_lemma => exact replaySummary_eq_of_integerRows integerReplay)

private theorem certificateCost :
    case11Rows2.sumNat (leafCost 256 params.box.nv case11Build) = case11Summary2.cost := by
  as_aux_lemma => exact certificateReplay.cost_eq

private theorem certificateRhs :
    case11Rows2.sumInt (leafRhs case11Build) = case11Summary2.rhs := by
  as_aux_lemma => exact certificateReplay.rhs_eq

private theorem certificatePositive :
    case11Rows2.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case11Build Row.pos) =
      case11Summary2.positive := by
  as_aux_lemma => exact certificateReplay.positive_eq

private theorem certificateNegative :
    case11Rows2.sumTrie (leafPack 256 (chunkLen params.box.nv 4) 4 case11Build Row.neg) =
      case11Summary2.negative := by
  as_aux_lemma => exact certificateReplay.negative_eq

/-- Kernel verification of all four quantities for this subtree. -/
theorem case11Summary2Checked :
    SummaryValid 256 params.box case11Build case11Rows2 case11Summary2 :=
  ⟨certificateCost, certificateRhs, certificatePositive, certificateNegative⟩

end Esgk.S4
