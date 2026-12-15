/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.OnePoint
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanInitial
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPower
public import LeanPool.TopologyByExample.Spaces.RationalSequenceCompactification
import LeanPool.TopologyByExample.Theorems.Compactness

/-!
# Sums of Franklin–Rajagopalan spaces: separation

The one-point compactification `K` of the rational sequence topology is compact Hausdorff, hence
normal, but not completely normal, since it contains the rational sequence topology, which is not
normal. So the sum `FR ⊕ K` of the Franklin–Rajagopalan space and `K` is normal (both summands
are) but neither completely nor perfectly normal; and the sum `FR^ℕ ⊕ K` of the countable power
with `K` is normal exactly when `FR^ℕ` is, and neither completely nor perfectly normal.

## Main statements

* `TopologyByExample.FranklinRajagopalan.not_completelyNormalSpace_onePoint_rationalSequence`:
  `K` is not completely normal.
* `TopologyByExample.FranklinRajagopalan.instNormalSpaceSumOnePoint`,
  `TopologyByExample.FranklinRajagopalan.not_completelyNormalSpace_sum_onePoint`,
  `TopologyByExample.FranklinRajagopalan.not_perfectlyNormalSpace_sum_onePoint`.
* `TopologyByExample.FranklinRajagopalanPower.normalSpace_sum_onePoint_iff`,
  `TopologyByExample.FranklinRajagopalanPower.not_completelyNormalSpace_sum_onePoint`,
  `TopologyByExample.FranklinRajagopalanPower.not_perfectlyNormalSpace_sum_onePoint`.

The sum `FR₁ ⊕ ℕ` of the first `ω₁` levels of the Franklin–Rajagopalan space with the discrete
natural numbers is normal, first countable, separable, Hausdorff and weakly locally compact, but
neither Lindelöf nor countably compact nor perfectly normal, in ZFC; it is completely normal
exactly when `FR₁` is (`TopologyByExample.FranklinRajagopalanInitial.instNormalSpaceSumNat`, ...,
`TopologyByExample.FranklinRajagopalanInitial.not_countablyCompactSpace_sum_nat`,
`TopologyByExample.FranklinRajagopalanInitial.completelyNormalSpace_sum_nat_iff`).

## Tags

Franklin–Rajagopalan space, one-point compactification, disjoint sum, normal, completely normal

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open scoped TopologyByExample

namespace TopologyByExample.FranklinRajagopalanPower

open FranklinRajagopalan

/-! ### The sum with the one-point compactification of the rational sequence topology -/

/-- The sum of the countable power with the one-point compactification of the rational sequence
topology is completely regular. -/
example : CompletelyRegularSpace ((ℕ → FranklinRajagopalan) ⊕ OnePoint RationalSequence) :=
  inferInstance

/-- The sum of the countable power with the one-point compactification of the rational sequence
topology is normal exactly when the countable power is, the compactification being compact
Hausdorff. -/
theorem normalSpace_sum_onePoint_iff :
    NormalSpace ((ℕ → FranklinRajagopalan) ⊕ OnePoint RationalSequence) ↔
      NormalSpace (ℕ → FranklinRajagopalan) :=
  normalSpace_sum_iff.trans (and_iff_left inferInstance)

/-- The sum of the countable power with the one-point compactification of the rational sequence
topology is not completely normal. -/
theorem not_completelyNormalSpace_sum_onePoint :
    ¬CompletelyNormalSpace ((ℕ → FranklinRajagopalan) ⊕ OnePoint RationalSequence) := fun h ↦
  not_completelyNormalSpace (completelyNormalSpace_sum_iff.1 h).1

/-- The sum of the countable power with the one-point compactification of the rational sequence
topology is not perfectly normal. -/
theorem not_perfectlyNormalSpace_sum_onePoint :
    ¬PerfectlyNormalSpace ((ℕ → FranklinRajagopalan) ⊕ OnePoint RationalSequence) := fun h ↦
  not_perfectlyNormalSpace (perfectlyNormalSpace_sum_iff.1 h).1

end TopologyByExample.FranklinRajagopalanPower

namespace TopologyByExample.FranklinRajagopalan

/-! ### The sum with the one-point compactification of the rational sequence topology -/

/-- The one-point compactification of the rational sequence topology is normal, being compact
Hausdorff. -/
example : NormalSpace (OnePoint RationalSequence) := inferInstance

/-- The one-point compactification of the rational sequence topology is not completely normal: it
contains the rational sequence topology, which is not normal. -/
theorem not_completelyNormalSpace_onePoint_rationalSequence :
    ¬CompletelyNormalSpace (OnePoint RationalSequence) :=
  TopologyByExample.not_completelyNormalSpace_onePoint RationalSequence.not_normalSpace

/-- The sum of the Franklin–Rajagopalan space with the one-point compactification of the rational
sequence topology is normal. -/
instance instNormalSpaceSumOnePoint :
    NormalSpace (FranklinRajagopalan ⊕ OnePoint RationalSequence) := inferInstance

/-- The sum of the Franklin–Rajagopalan space with the one-point compactification of the rational
sequence topology is completely regular. -/
example : CompletelyRegularSpace (FranklinRajagopalan ⊕ OnePoint RationalSequence) :=
  inferInstance

/-- The sum of the Franklin–Rajagopalan space with the one-point compactification of the rational
sequence topology is not completely normal, since the compactification is not. -/
theorem not_completelyNormalSpace_sum_onePoint :
    ¬CompletelyNormalSpace (FranklinRajagopalan ⊕ OnePoint RationalSequence) := fun h ↦
  not_completelyNormalSpace_onePoint_rationalSequence (completelyNormalSpace_sum_iff.1 h).2

/-- The sum of the Franklin–Rajagopalan space with the one-point compactification of the rational
sequence topology is not perfectly normal. -/
theorem not_perfectlyNormalSpace_sum_onePoint :
    ¬PerfectlyNormalSpace (FranklinRajagopalan ⊕ OnePoint RationalSequence) := fun h ↦
  not_perfectlyNormalSpace (perfectlyNormalSpace_sum_iff.1 h).1

end TopologyByExample.FranklinRajagopalan

namespace TopologyByExample.FranklinRajagopalanInitial

open Set Filter Topology TopologicalSpace
open Cardinal hiding univ

/-! ### The sum with the discrete natural numbers -/

/-- The sum with the discrete natural numbers is normal. -/
instance instNormalSpaceSumNat : NormalSpace (FranklinRajagopalanInitial ⊕ ℕ) := inferInstance

/-- The sum with the discrete natural numbers is first countable. -/
instance instFirstCountableTopologySumNat :
    FirstCountableTopology (FranklinRajagopalanInitial ⊕ ℕ) := inferInstance

/-- The sum with the discrete natural numbers is separable. -/
instance instSeparableSpaceSumNat : SeparableSpace (FranklinRajagopalanInitial ⊕ ℕ) :=
  inferInstance

/-- The sum with the discrete natural numbers is Hausdorff. -/
instance instT2SpaceSumNat : T2Space (FranklinRajagopalanInitial ⊕ ℕ) := inferInstance

/-- The sum with the discrete natural numbers is weakly locally compact. -/
theorem weaklyLocallyCompactSpace_sum_nat :
    WeaklyLocallyCompactSpace (FranklinRajagopalanInitial ⊕ ℕ) :=
  weaklyLocallyCompactSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩

/-- The sum with the discrete natural numbers is not Lindelöf. -/
theorem not_lindelofSpace_sum_nat : ¬LindelofSpace (FranklinRajagopalanInitial ⊕ ℕ) := fun h ↦
  not_lindelofSpace (lindelofSpace_sum_iff.1 h).1

/-- **The sum with the discrete natural numbers is not countably compact, in ZFC.** -/
theorem not_countablyCompactSpace_sum_nat :
    ¬CountablyCompactSpace (FranklinRajagopalanInitial ⊕ ℕ) := fun h ↦
  DiscreteNat.not_countablyCompactSpace (countablyCompactSpace_sum_iff.1 h).2

/-- The sum with the discrete natural numbers is not sequentially compact. -/
theorem not_seqCompactSpace_sum_nat : ¬SeqCompactSpace (FranklinRajagopalanInitial ⊕ ℕ) :=
  fun _ ↦ not_countablyCompactSpace_sum_nat inferInstance

/-- The sum with the discrete natural numbers is not perfectly normal. -/
theorem not_perfectlyNormalSpace_sum_nat :
    ¬PerfectlyNormalSpace (FranklinRajagopalanInitial ⊕ ℕ) := fun h ↦
  not_perfectlyNormalSpace (perfectlyNormalSpace_sum_iff.1 h).1

/-- The sum with the discrete natural numbers is completely normal exactly when the space is. -/
theorem completelyNormalSpace_sum_nat_iff :
    CompletelyNormalSpace (FranklinRajagopalanInitial ⊕ ℕ) ↔
      CompletelyNormalSpace FranklinRajagopalanInitial :=
  completelyNormalSpace_sum_iff.trans (and_iff_left inferInstance)

/-- If `𝔠 < 2 ^ ℵ₁`, the sum with the discrete natural numbers is not completely normal. -/
theorem not_completelyNormalSpace_sum_nat_of_continuum_lt (h : 𝔠 < 2 ^ (ℵ₁ : Cardinal.{0})) :
    ¬CompletelyNormalSpace (FranklinRajagopalanInitial ⊕ ℕ) := fun hcn ↦
  not_completelyNormalSpace_of_continuum_lt h (completelyNormalSpace_sum_nat_iff.1 hcn)

end TopologyByExample.FranklinRajagopalanInitial
