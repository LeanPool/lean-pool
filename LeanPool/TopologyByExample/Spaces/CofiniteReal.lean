/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import LeanPool.TopologyByExample.Theorems.CofiniteTopology

/-!
# The cofinite topology on the real line

Mathlib's `CofiniteTopology ℝ` is the set of real numbers with the *cofinite topology*: a set is
open if it is empty or its complement is finite. Its closed sets are the finite sets and the whole
space.

The general facts about cofinite topologies it relies on are in
`TopologyByExample.Theorems.CofiniteTopology`: Mathlib provides that the space is T₁ and compact
(indeed Noetherian); since `ℝ` is uncountable and has the cardinality of the continuum, it is
moreover not first countable, separable, sequentially compact, not Hausdorff, path connected and
locally path connected. This is where the reals differ from the cofinite topology on the natural
numbers, which is connected but not path connected.

## Main statements

* `TopologyByExample.CofiniteReal.t1Space`, `TopologyByExample.CofiniteReal.compactSpace`,
  `TopologyByExample.CofiniteReal.not_t2Space`,
  `TopologyByExample.CofiniteReal.not_firstCountableTopology`,
  `TopologyByExample.CofiniteReal.separableSpace`, `TopologyByExample.CofiniteReal.seqCompactSpace`,
  `TopologyByExample.CofiniteReal.joined`,
  `TopologyByExample.CofiniteReal.locallyPathConnectedSpace`,
  `TopologyByExample.CofiniteReal.preconnectedSpace`.
* `TopologyByExample.CofiniteReal.continuous_of_injective`: every injective map from a T₁ space,
  such as an interval, is continuous.
* `TopologyByExample.CofiniteReal.nonempty_inter`: two nonempty open sets meet.
* `TopologyByExample.CofiniteReal.isPathConnected_of_isOpen`: every nonempty open set is path
  connected.

## Tags

cofinite topology, finite complement topology, counterexample, path connected, T₁, not Hausdorff

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace unitInterval Cardinal

namespace TopologyByExample

namespace CofiniteReal

/-- The reals have the cardinality of the continuum. -/
theorem continuum_le : 𝔠 ≤ #ℝ := mk_real.ge

/-- The cofinite topology on `ℝ` is T₁. -/
theorem t1Space : T1Space (_root_.CofiniteTopology ℝ) := inferInstance

/-- The cofinite topology on `ℝ` is compact. -/
theorem compactSpace : CompactSpace (_root_.CofiniteTopology ℝ) := inferInstance

/-- The cofinite topology on `ℝ` is connected. -/
theorem preconnectedSpace : PreconnectedSpace (_root_.CofiniteTopology ℝ) := inferInstance

/-- In the cofinite topology on `ℝ`, two nonempty open sets meet. -/
theorem nonempty_inter {U V : Set (_root_.CofiniteTopology ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hU' : U.Nonempty) (hV' : V.Nonempty) : (U ∩ V).Nonempty :=
  CofiniteTopology.nonempty_inter hU hV hU' hV'

/-- The cofinite topology on `ℝ` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space (_root_.CofiniteTopology ℝ) := CofiniteTopology.not_t2Space

/-- The cofinite topology on `ℝ` is not first countable. -/
theorem not_firstCountableTopology : ¬FirstCountableTopology (_root_.CofiniteTopology ℝ) :=
  CofiniteTopology.not_firstCountableTopology

/-- The cofinite topology on `ℝ` is separable. -/
theorem separableSpace : SeparableSpace (_root_.CofiniteTopology ℝ) :=
  CofiniteTopology.separableSpace

/-- The cofinite topology on `ℝ` is sequentially compact. -/
theorem seqCompactSpace : SeqCompactSpace (_root_.CofiniteTopology ℝ) :=
  CofiniteTopology.seqCompactSpace

/-- Every injective map from a T₁ space, such as an interval, to the cofinite topology on `ℝ` is
continuous. -/
theorem continuous_of_injective {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {f : Y → _root_.CofiniteTopology ℝ} (hf : Function.Injective f) : Continuous f :=
  CofiniteTopology.continuous_of_injective hf

/-- Any two points of the cofinite topology on `ℝ` are joined by a path. -/
theorem joined (x y : _root_.CofiniteTopology ℝ) : Joined x y :=
  CofiniteTopology.joined continuum_le x y

/-- In the cofinite topology on `ℝ`, every nonempty open set is path connected. -/
theorem isPathConnected_of_isOpen {U : Set (_root_.CofiniteTopology ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) : IsPathConnected U :=
  CofiniteTopology.isPathConnected_of_finite_compl continuum_le
    (_root_.CofiniteTopology.isOpen_iff.1 hU hne) hne

/-- The cofinite topology on `ℝ` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace (_root_.CofiniteTopology ℝ) :=
  CofiniteTopology.locallyPathConnectedSpace continuum_le

end CofiniteReal

end TopologyByExample
