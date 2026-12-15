/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Separation.Regular

/-!
# The separation quotient

The separation quotient `SeparationQuotient X` (the T₀ or Kolmogorov quotient) identifies points
of `X` that have the same neighbourhoods. The quotient map `SeparationQuotient.mk` is continuous,
open, closed and surjective, and inducing, so many properties pass from `X` to the quotient, and
some back. This file collects those the content needs and that Mathlib lacks.

## Main statements

* `SeparationQuotient.instFirstCountableTopology`, `SeparationQuotient.instSeparableSpace`,
  `SeparationQuotient.instCountablyCompactSpace`: first countability, separability and countable
  compactness pass to the separation quotient.
* `SeparationQuotient.compactSpace_iff`: `CompactSpace (SeparationQuotient X) ↔ CompactSpace X`.
* `SeparationQuotient.normalSpace_iff`: `NormalSpace (SeparationQuotient X) ↔ NormalSpace X`.
  Mathlib proves that the quotient of a normal space is normal. For the converse, a closed set `s`
  of `X` is saturated (`mk ⁻¹' (mk '' s) = s`) and the quotient map is closed, so disjoint closed
  sets of `X` have disjoint closed images; their neighbourhood filters in the quotient are
  disjoint, and pulling back along `mk` gives the neighbourhood filters of the original sets
  (`SeparationQuotient.comap_mk_nhdsSet`).
* `TopologyByExample.not_compactSpace_of_not_normalSpace`: a regular space that is not normal is
  not compact.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

open TopologicalSpace

namespace SeparationQuotient

variable {X : Type*} [TopologicalSpace X]

/-- The separation quotient of a first countable space is first countable. -/
instance instFirstCountableTopology [FirstCountableTopology X] :
    FirstCountableTopology (SeparationQuotient X) :=
  ⟨surjective_mk.forall.2 fun x ↦ by rw [← map_mk_nhds]; infer_instance⟩

/-- The separation quotient of a separable space is separable. -/
instance instSeparableSpace [SeparableSpace X] : SeparableSpace (SeparationQuotient X) :=
  surjective_mk.denseRange.separableSpace continuous_mk

/-- The separation quotient of a countably compact space is countably compact. -/
instance instCountablyCompactSpace [CountablyCompactSpace X] :
    CountablyCompactSpace (SeparationQuotient X) :=
  ⟨by simpa [range_mk] using
    (CountablyCompactSpace.isCountablyCompact_univ (E := X)).image continuous_mk⟩

/-- A space is compact if and only if its separation quotient is compact. -/
theorem compactSpace_iff : CompactSpace (SeparationQuotient X) ↔ CompactSpace X := by
  refine ⟨fun _ ↦ ⟨?_⟩, fun _ ↦ ⟨?_⟩⟩
  · rw [isInducing_mk.isCompact_iff, Set.image_univ, range_mk]
    exact isCompact_univ
  · simpa [range_mk] using (isCompact_univ (X := X)).image continuous_mk

/-- The separation quotient of a compact space is compact. -/
instance instCompactSpace [CompactSpace X] : CompactSpace (SeparationQuotient X) :=
  compactSpace_iff.2 ‹_›

/-- A space is normal if and only if its separation quotient is normal. -/
theorem normalSpace_iff : NormalSpace (SeparationQuotient X) ↔ NormalSpace X := by
  refine ⟨fun _ ↦ ⟨fun s t hs ht hd ↦ separatedNhds_iff_disjoint.2 ?_⟩, fun _ ↦ inferInstance⟩
  have hd' : Disjoint (mk '' s) (mk '' t) := by
    rw [← Set.disjoint_preimage_iff surjective_mk, preimage_image_mk_closed hs,
      preimage_image_mk_closed ht]
    exact hd
  have := disjoint_nhdsSet_nhdsSet (isClosedMap_mk s hs) (isClosedMap_mk t ht) hd'
  rw [← Filter.disjoint_comap_iff surjective_mk, comap_mk_nhdsSet, comap_mk_nhdsSet,
    preimage_image_mk_closed hs, preimage_image_mk_closed ht] at this
  exact this

end SeparationQuotient

namespace TopologyByExample

/-- A regular space that is not normal is not compact: a compact space is Lindelöf, and a regular
Lindelöf space is normal. -/
theorem not_compactSpace_of_not_normalSpace {X : Type*} [TopologicalSpace X] [RegularSpace X]
    (h : ¬NormalSpace X) : ¬CompactSpace X := fun _ ↦ h inferInstance

end TopologyByExample
