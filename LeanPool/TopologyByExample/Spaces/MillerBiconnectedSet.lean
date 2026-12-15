/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerCHRecursion

/-!
# Miller's planar biconnected set without a dispersion point

Under the continuum hypothesis, `MillerBiconnectedSet` is the planar subspace of
`MillerPlane.carrier` produced by the simultaneous transfinite recursion in
`A3MillerCHRecursion`. It is metrizable, second countable, nontrivial, widely
connected, biconnected, has no dispersion point, and is not completely metrizable.
If the continuum hypothesis fails, the carrier defaults to the empty set.

This file was written by Gemini (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample

/-- The subset of `MillerPlane.carrier` produced by Miller's CH construction,
defaulting to the empty set when CH fails. -/
def millerBiconnectedSet : Set MillerPlane.carrier := by
  classical
  exact if h : continuum.{0} = aleph 1 then MillerCH.constructedSet h else ∅

/-- Miller's planar biconnected set without a dispersion point. -/
abbrev MillerBiconnectedSet := millerBiconnectedSet

namespace MillerBiconnectedSet

/-- Under CH, the underlying set is the transfinite recursion output. -/
theorem millerBiconnectedSet_eq (hCH : continuum.{0} = aleph 1) :
    millerBiconnectedSet = MillerCH.constructedSet hCH := by
  unfold millerBiconnectedSet
  exact dite_eq_left hCH

/-- Under CH, Miller's space is dense in the planar bucket-handle carrier. -/
theorem dense (hCH : continuum.{0} = aleph 1) : Dense millerBiconnectedSet := by
  rw [millerBiconnectedSet_eq hCH]
  exact MillerCH.dense_constructedSet hCH

/-- Under CH, Miller's space meets every composant of the carrier in a countable set. -/
theorem countable_composant_inter (hCH : continuum.{0} = aleph 1) (q : MillerPlane.carrier) :
    (millerBiconnectedSet ∩ composant q).Countable := by
  rw [millerBiconnectedSet_eq hCH]
  exact MillerCH.countable_composant_inter_constructedSet hCH q

/-- Under CH, Miller's space has at least two points. -/
theorem nontrivial (hCH : continuum.{0} = aleph 1) : Nontrivial MillerBiconnectedSet := by
  change Nontrivial millerBiconnectedSet
  rw [millerBiconnectedSet_eq hCH]
  exact MillerCH.nontrivial_constructedSet hCH

/-- Under CH, Miller's space is nonempty. -/
theorem nonempty (hCH : continuum.{0} = aleph 1) : Nonempty MillerBiconnectedSet := by
  have := nontrivial hCH
  infer_instance

/-- As a subspace of the Euclidean plane, Miller's space is metrizable. -/
theorem metrizableSpace : MetrizableSpace MillerBiconnectedSet := inferInstance

/-- As a subspace of the Euclidean plane, Miller's space is second countable. -/
theorem secondCountableTopology : SecondCountableTopology MillerBiconnectedSet := inferInstance

/-- Under CH, Miller's space is widely connected. -/
theorem widelyConnectedSpace (hCH : continuum.{0} = aleph 1) :
    WidelyConnectedSpace MillerBiconnectedSet := by
  change WidelyConnectedSpace millerBiconnectedSet
  rw [millerBiconnectedSet_eq hCH]
  exact MillerCH.widelyConnectedSpace_constructedSet hCH

/-- Under CH, Miller's space is connected. -/
theorem connectedSpace (hCH : continuum.{0} = aleph 1) :
    ConnectedSpace MillerBiconnectedSet := by
  have := (widelyConnectedSpace hCH).toPreconnectedSpace
  exact ⟨nonempty hCH⟩

/-- Under CH, Miller's space is biconnected. -/
theorem biconnectedSpace (hCH : continuum.{0} = aleph 1) :
    BiconnectedSpace MillerBiconnectedSet := by
  change BiconnectedSpace millerBiconnectedSet
  rw [millerBiconnectedSet_eq hCH]
  exact (MillerCH.biconnected_no_dispersion_constructedSet hCH).1

/-- Under CH, Miller's space has no dispersion point. -/
theorem not_hasDispersionPoint (hCH : continuum.{0} = aleph 1) :
    ¬HasDispersionPoint MillerBiconnectedSet := by
  change ¬HasDispersionPoint millerBiconnectedSet
  rw [millerBiconnectedSet_eq hCH]
  exact (MillerCH.biconnected_no_dispersion_constructedSet hCH).2

/-- Under CH, Miller's space is not completely metrizable. -/
theorem not_isCompletelyMetrizableSpace (hCH : continuum.{0} = aleph 1) :
    ¬IsCompletelyMetrizableSpace MillerBiconnectedSet := by
  change ¬IsCompletelyMetrizableSpace millerBiconnectedSet
  rw [millerBiconnectedSet_eq hCH]
  exact MillerCH.not_isCompletelyMetrizableSpace_constructedSet hCH

end MillerBiconnectedSet
end TopologyByExample
