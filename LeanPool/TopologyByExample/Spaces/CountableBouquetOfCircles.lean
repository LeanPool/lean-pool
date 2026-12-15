/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Instances.Int
public import LeanPool.TopologyByExample.Spaces.Earring
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.CollapseQuotient

/-!
# The countable bouquet of circles

The real line with the integers collapsed to a single point: `ℝ / ℤ` in the sense of collapsing a
subset, not of the quotient group. Each interval `[n, n + 1]` becomes a circle, and the circles
meet only at the collapsed point.

## Main definitions

* `TopologyByExample.CountableBouquet`: the space.

## Main statements

* Instances: `T1Space`, `PerfectlyNormalSpace`, `ParacompactSpace`, `SigmaCompactSpace`,
  `SeparableSpace`, `LocallyPathConnectedSpace`, `PathPreconnectedSpace`, `BaireSpace`.
* `TopologyByExample.CountableBouquet.not_firstCountableTopology`: the space is not first
  countable.
* `TopologyByExample.CountableBouquet.not_nonempty_homeomorph_hawaiianEarring`: it is not
  homeomorphic to the Hawaiian earring.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-- The integers, as a subset of the real line. -/
def integerPoints : Set ℝ := range ((↑) : ℤ → ℝ)

theorem isClosed_integerPoints : IsClosed integerPoints :=
  Int.isClosedEmbedding_coe_real.isClosed_range

theorem interior_integerPoints : interior integerPoints = ∅ :=
  interior_eq_empty_iff_dense_compl.2 ((Set.countable_range _).dense_compl ℝ)

theorem infinite_integerPoints : integerPoints.Infinite :=
  infinite_range_of_injective Int.cast_injective

theorem isDiscrete_integerPoints : IsDiscrete integerPoints := by
  rw [isDiscrete_iff_discreteTopology]
  have e := Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph
  exact e.symm.isEmbedding.discreteTopology

/-- The **countable bouquet of circles**: the real line with the integers collapsed to a point. -/
abbrev CountableBouquet : Type := Collapse integerPoints

namespace CountableBouquet

/-- The space is T₁. -/
instance : T1Space CountableBouquet := Collapse.t1Space isClosed_integerPoints

/-- The space is perfectly normal. -/
instance : PerfectlyNormalSpace CountableBouquet :=
  (Collapse.metrizable_collapse isClosed_integerPoints).2.1

/-- The space is paracompact. -/
instance : ParacompactSpace CountableBouquet :=
  (Collapse.metrizable_collapse isClosed_integerPoints).2.2

/-- The space is a Baire space. -/
instance : BaireSpace CountableBouquet :=
  Collapse.baireSpace isClosed_integerPoints interior_integerPoints

/-- The space is σ-compact, as a continuous image of the real line. -/
instance : SigmaCompactSpace CountableBouquet := by
  rw [← isSigmaCompact_univ_iff, ← image_univ_of_surjective Collapse.surjective_mk]
  exact isSigmaCompact_univ.image Collapse.continuous_mk

/-- Any two points are joined by a path, the image of a path in the real line. -/
instance : PathPreconnectedSpace CountableBouquet := by
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Collapse.surjective_mk p
  obtain ⟨y, rfl⟩ := Collapse.surjective_mk q
  exact (PathConnectedSpace.joined x y).map Collapse.continuous_mk

/-- The space is not first countable: there is no countable neighbourhood base at the point to
which the integers are collapsed. -/
theorem not_firstCountableTopology : ¬FirstCountableTopology CountableBouquet :=
  Collapse.not_firstCountableTopology isClosed_integerPoints subset_rfl infinite_integerPoints
    isClosed_integerPoints isDiscrete_integerPoints
    (by rw [interior_integerPoints]; exact disjoint_empty _)

/-- The countable bouquet of circles is not homeomorphic to the Hawaiian earring, which is first
countable. -/
theorem not_nonempty_homeomorph_hawaiianEarring :
    ¬Nonempty (CountableBouquet ≃ₜ HawaiianEarring) := by
  rintro ⟨e⟩
  exact not_firstCountableTopology e.isInducing.firstCountableTopology

end CountableBouquet

end TopologyByExample
