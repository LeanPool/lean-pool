/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.IntervalPathExtension
public import LeanPool.TopologyByExample.Theorems.CompleteLocallyConnected
public import LeanPool.TopologyByExample.Theorems.HausdorffPathImage
public import LeanPool.TopologyByExample.Theorems.PathToArc
public import LeanPool.TopologyByExample.Theorems.LocalArcBasics
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

/-!
# The Hahn–Mazurkiewicz theorem

A Cantor-set surjection onto a compact locally connected metric continuum
extends over the interval gaps using uniformly small paths. This gives an
actual continuous interval surjection. The converse and the arc consequences
reuse compact-image and path-extraction results.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.Peano

/-- The right endpoint belongs to the ternary Cantor set. -/
theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  apply mem_iInter.mpr
  intro n
  induction n with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

/-- The ternary Cantor set, as a closed interval subset with both endpoints. -/
def cantorClosedSet : IntervalClosedSet where
  carrier := cantorSet
  isClosed := isClosed_cantorSet
  subset_unitInterval := cantorSet_subset_unitInterval
  zero_mem := zero_mem_cantorSet
  one_mem := one_mem_cantorSet

/-- The Hausdorff–Alexandroff surjection transported to the ternary Cantor set. -/
theorem exists_cantor_surjection {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ f : C(cantorSet, X), Function.Surjective f := by
  obtain ⟨f, hf, hfs⟩ := exists_nat_bool_continuous_surjective_of_compact X
  exact ⟨⟨f ∘ cantorSetHomeomorphNatToBool, hf.comp cantorSetHomeomorphNatToBool.continuous⟩,
    hfs.comp cantorSetHomeomorphNatToBool.surjective⟩

/-- Every nonempty compact connected locally connected metric space is an interval image. -/
theorem exists_interval_surjection {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyConnectedSpace X] :
    ∃ g : C(unitInterval, X), Function.Surjective g := by
  let : LocallyPathConnectedSpace X := LocallyConnectedPaths.locallyPathConnectedSpace
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨f, hfs⟩ := exists_cantor_surjection (X := X)
  obtain ⟨g, hg⟩ := cantorClosedSet.exists_continuous_extension f f.continuous
  refine ⟨g, ?_⟩
  intro x
  obtain ⟨c, hc⟩ := hfs x
  let t : unitInterval := ⟨c, cantorClosedSet.subset_unitInterval c.property⟩
  exact ⟨t, (hg t c.property).trans hc⟩

/-- The Hahn–Mazurkiewicz characterization, including degenerate spaces and nonemptiness. -/
theorem hahn_mazurkiewicz {X : Type*} [TopologicalSpace X] [T2Space X] :
    (∃ g : C(unitInterval, X), Function.Surjective g) ↔
      Nonempty X ∧ CompactSpace X ∧ MetrizableSpace X ∧ PreconnectedSpace X ∧
        LocallyConnectedSpace X := by
  constructor
  · rintro ⟨g, hg⟩
    let : Nonempty X := ⟨g 0⟩
    let : CompactSpace X := ⟨by simpa only [hg.range_eq] using isCompact_range g.continuous⟩
    let : SecondCountableTopology X := secondCountable_of_compact_surjection g.continuous hg
    let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    let : PathConnectedSpace unitInterval := PathConnectedSpace.of_locallyPathConnectedSpace
    let : PathConnectedSpace X := hg.pathConnectedSpace g.continuous
    let : LocallyConnectedSpace X :=
      (Topology.IsQuotientMap.of_surjective_continuous
        hg g.continuous).isCoinducing.locallyConnectedSpace
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  · rintro ⟨hne, hc, hm, hconn, hlc⟩
    let := hne
    let := hc
    let := hm
    let := hconn
    let := hlc
    let : ConnectedSpace X := ⟨inferInstance⟩
    let := metrizableSpaceMetric X
    exact exists_interval_surjection

/-- Compact connected metrizable locally connected spaces are arc connected. -/
theorem arcConnectedSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X] :
    ArcConnectedSpace X := by
  let := metrizableSpaceMetric X
  let : LocallyPathConnectedSpace X := LocallyConnectedPaths.locallyPathConnectedSpace
  by_cases h : Nonempty X
  · let := h
    let : ConnectedSpace X := ⟨inferInstance⟩
    let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
    exact arcConnectedSpace_of_t2_pathPreconnected
  · let : IsEmpty X := not_nonempty_iff.mp h
    exact ⟨fun x ↦ isEmptyElim x⟩

/-- Compact metrizable locally connected spaces are locally arc connected. -/
theorem locallyArcConnectedSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [LocallyConnectedSpace X] : LocallyArcConnectedSpace X := by
  let := metrizableSpaceMetric X
  let : LocallyPathConnectedSpace X := LocallyConnectedPaths.locallyPathConnectedSpace
  exact locallyArcConnectedSpace_of_t2_locallyPathConnected

/-- Every open subset of a compact metrizable locally connected space is locally arc connected. -/
theorem locallyArcConnectedSpace_open {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) :
    LocallyArcConnectedSpace U := by
  let : LocallyArcConnectedSpace X := locallyArcConnectedSpace
  exact locallyArcConnectedSpace_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal

end TopologyByExample.Peano
