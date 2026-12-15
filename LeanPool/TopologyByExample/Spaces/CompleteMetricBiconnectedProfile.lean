/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.MetricSpace.Polish
public import LeanPool.TopologyByExample.Spaces.CompleteMetricBiconnected

/-!
# Content profile declarations for the CH complete metric biconnected space

This file exposes the standalone property declarations for
`TopologyByExample.Conj5Complete.Space` used by the content catalogue.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Cardinal TopologicalSpace

namespace TopologyByExample.CompleteMetricBiconnected

/-- The CH non-separable completely metrizable biconnected space without a dispersion point. -/
abbrev Space (hCH : continuum.{0} = aleph 1) : Type :=
  TopologyByExample.Conj5Complete.Space hCH

/-- Under CH, the space is nonempty. -/
theorem nonempty (hCH : continuum.{0} = aleph 1) : Nonempty (Space hCH) :=
  inferInstance

/-- Under CH, the space is nontrivial. -/
theorem nontrivial (hCH : continuum.{0} = aleph 1) : Nontrivial (Space hCH) :=
  inferInstance

/-- Under CH, the space is completely metrizable. -/
theorem isCompletelyMetrizableSpace (hCH : continuum.{0} = aleph 1) :
    IsCompletelyMetrizableSpace (Space hCH) :=
  inferInstance

/-- Under CH, the space is biconnected. -/
theorem biconnectedSpace (hCH : continuum.{0} = aleph 1) :
    BiconnectedSpace (Space hCH) :=
  (TopologyByExample.Conj5Complete.biconnected_no_dispersion hCH).1

/-- Under CH, the space has no dispersion point. -/
theorem not_hasDispersionPoint (hCH : continuum.{0} = aleph 1) :
    ¬HasDispersionPoint (Space hCH) :=
  (TopologyByExample.Conj5Complete.biconnected_no_dispersion hCH).2

/-- Under CH, the space is not separable. -/
theorem not_separableSpace (hCH : continuum.{0} = aleph 1) :
    ¬SeparableSpace (Space hCH) :=
  TopologyByExample.Conj5Complete.not_separableSpace hCH

end TopologyByExample.CompleteMetricBiconnected
