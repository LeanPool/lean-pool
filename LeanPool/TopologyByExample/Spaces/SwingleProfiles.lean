/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.Swingle
public import LeanPool.TopologyByExample.Theorems.DenseFilterExpansion
public import LeanPool.TopologyByExample.Theorems.RadialGraph
public import LeanPool.TopologyByExample.Theorems.NaturalsPowerMetacompact
public import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Spaces.ArensSquare
public import LeanPool.TopologyByExample.Spaces.ScottArensSquare

/-!
# Biconnected expansions of the Swingle space

Replace one point of the widely connected metric space by a totally disconnected
fibre, then refine the open graph by a maximal filter of dense sets. Refining
the whole graph and fibre together gives countable metacompactness. Restricting
the refinement to the graph preserves the closed fibre, which contains a closed
copy of the continuum power of the discrete naturals.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

namespace Swingle

/-- A point to replace by the closed fibre. -/
def basePoint : Space := Classical.arbitrary Space

variable (D : Type) [TopologicalSpace D] [Nonempty D] [SeparableSpace D]

/-- The open graph in the radial replacement of a point. -/
abbrev graphCore : Set (RadialGraph basePoint D) := range (RadialGraph.graph (p := basePoint))

local instance : SecondCountableTopology (graphCore D) :=
  RadialGraph.isOpenEmbedding_graph.isEmbedding.toHomeomorph.symm.isEmbedding
    |>.secondCountableTopology

/-- Filter data based on the second countable graph. -/
def graphData [T2Space D] [TotallyDisconnectedSpace D] :
    DenseFilterExpansion.Data (RadialGraph basePoint D) :=
  DenseFilterExpansion.ofCore (graphCore D) RadialGraph.isOpenEmbedding_graph.isOpen_range
    RadialGraph.denseRange_graph

@[simp] theorem graphData_core [T2Space D] [TotallyDisconnectedSpace D] :
    (graphData D).core = graphCore D := DenseFilterExpansion.ofCore_core ..

private theorem not_strong_graph : ¬StronglyConnectedSpace (RadialGraph basePoint D) := by
  intro hs
  obtain ⟨x, hx⟩ := exists_ne basePoint
  let f : C(RadialGraph basePoint D, ℝ) :=
    ⟨fun z ↦ dist (RadialGraph.proj z) basePoint, RadialGraph.continuous_proj.dist continuous_const⟩
  have he := hs.apply_eq_apply f (RadialGraph.fibre (Classical.arbitrary D))
    (RadialGraph.graph ⟨x, hx⟩)
  change dist basePoint basePoint = dist x basePoint at he
  rw [dist_self] at he
  exact (dist_pos.mpr hx).ne he

private theorem not_t25_graph (h : ¬T25Space D) : ¬T25Space (RadialGraph basePoint D) :=
  fun _ ↦ h (RadialGraph.isClosedEmbedding_fibre (p := basePoint) (D := D)).isEmbedding.t25Space

private theorem not_fh_graph (h : ¬FunctionallyHausdorffSpace D) :
    ¬FunctionallyHausdorffSpace (RadialGraph basePoint D) :=
  fun _ ↦ h (FunctionallyHausdorffSpace.of_injective_continuous
    (RadialGraph.fibre_injective (p := basePoint)) RadialGraph.isClosedEmbedding_fibre.continuous)

private theorem t25_graph [T25Space D] : T25Space (RadialGraph basePoint D) := by
  let : T25Space (UniformCone D) := UniformCone.t25Space
  exact IsEmbedding.subtypeVal.t25Space

private theorem fh_graph [FunctionallyHausdorffSpace D] :
    FunctionallyHausdorffSpace (RadialGraph basePoint D) := by
  let : FunctionallyHausdorffSpace (UniformCone D) := UniformCone.functionallyHausdorffSpace
  exact FunctionallyHausdorffSpace.of_injective_continuous Subtype.val_injective
    continuous_subtype_val

variable [T2Space D] [TotallyDisconnectedSpace D]

/-- Refine only the graph, preserving the closed fibre. -/
abbrev Local := (graphData D).Space (graphData D).core

/-- Refine the graph and its closed fibre together. -/
abbrev Global := (graphData D).Space univ

private theorem not_cm_local (h : ¬CountablyMetacompactSpace D) :
    ¬CountablyMetacompactSpace (Local D) := by
  intro hs
  apply h
  apply ((graphData D).isClosedEmbedding_lift (graphData D).core
    (RadialGraph.isClosedEmbedding_fibre (p := basePoint) (D := D)) ?_).countablyMetacompactSpace
  intro y
  rw [graphData_core]
  exact fun he ↦ (RadialGraph.mem_range_graph_iff _).mp he rfl

private theorem not_cm_sum {Y : Type} [TopologicalSpace Y] :
    ¬CountablyMetacompactSpace (NaturalsContinuumPower ⊕ Y) := fun _ ↦
  NaturalsPowerMetacompact.not_countablyMetacompactContinuum
    (IsClosedEmbedding.inl (X := NaturalsContinuumPower) (Y := Y)).countablyMetacompactSpace

end Swingle

open Swingle

local instance : SeparableSpace NaturalsContinuumPower := NaturalsContinuumPower.separableSpace

/-- The local dense-filter expansion with fibre the Arens square and the power of the naturals. -/
abbrev SwingleArensLocal := Swingle.Local (NaturalsContinuumPower ⊕ ArensSquare)

namespace SwingleArensLocal

theorem nonempty : Nonempty SwingleArensLocal :=
  inferInstance

theorem nontrivial : Nontrivial SwingleArensLocal :=
  inferInstance

theorem t2Space : T2Space SwingleArensLocal :=
  inferInstance

theorem not_regularSpace : ¬RegularSpace SwingleArensLocal :=
  (graphData _).not_regular _ Subset.rfl (graphData _).isOpen_core

theorem biconnectedSpace : BiconnectedSpace SwingleArensLocal :=
  (graphData _).biconnectedSpace _ Subset.rfl

theorem not_hasDispersionPoint : ¬HasDispersionPoint SwingleArensLocal :=
  (graphData _).not_hasDispersionPoint _ Subset.rfl

theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace SwingleArensLocal :=
  (graphData _).not_stronglyConnected _ (not_strong_graph _)

theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace SwingleArensLocal :=
  not_cm_local _ not_cm_sum

theorem not_t25Space : ¬T25Space SwingleArensLocal :=
  fun _ ↦ not_t25_graph (NaturalsContinuumPower ⊕ ArensSquare)
    (fun h ↦ ArensSquare.not_t25Space (t25Space_sum_iff.mp h).2)
    ((graphData _).t25Space_of_expansion (graphData _).core)

end SwingleArensLocal

/-- The global dense-filter expansion with fibre the Arens square and the power of the naturals. -/
abbrev SwingleArensGlobal := Swingle.Global (NaturalsContinuumPower ⊕ ArensSquare)

namespace SwingleArensGlobal

theorem nonempty : Nonempty SwingleArensGlobal :=
  inferInstance

theorem nontrivial : Nontrivial SwingleArensGlobal :=
  inferInstance

theorem t2Space : T2Space SwingleArensGlobal :=
  inferInstance

theorem not_regularSpace : ¬RegularSpace SwingleArensGlobal :=
  (graphData _).not_regular univ (subset_univ _) isOpen_univ

theorem biconnectedSpace : BiconnectedSpace SwingleArensGlobal :=
  (graphData _).biconnectedSpace univ (subset_univ _)

theorem not_hasDispersionPoint : ¬HasDispersionPoint SwingleArensGlobal :=
  (graphData _).not_hasDispersionPoint univ (subset_univ _)

theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace SwingleArensGlobal :=
  (graphData _).not_stronglyConnected univ (not_strong_graph _)

theorem countablyMetacompactSpace : CountablyMetacompactSpace SwingleArensGlobal :=
  (graphData _).countablyMetacompactSpace

theorem not_t25Space : ¬T25Space SwingleArensGlobal :=
  fun _ ↦ not_t25_graph (NaturalsContinuumPower ⊕ ArensSquare)
    (fun h ↦ ArensSquare.not_t25Space (t25Space_sum_iff.mp h).2)
    ((graphData _).t25Space_of_expansion univ)

end SwingleArensGlobal

/-- The local dense-filter expansion with fibre Scott's square and the power of the naturals. -/
abbrev SwingleScottLocal := Swingle.Local (NaturalsContinuumPower ⊕ ScottArensSquare)

namespace SwingleScottLocal

theorem nonempty : Nonempty SwingleScottLocal :=
  inferInstance

theorem nontrivial : Nontrivial SwingleScottLocal :=
  inferInstance

theorem t2Space : T2Space SwingleScottLocal :=
  inferInstance

theorem not_regularSpace : ¬RegularSpace SwingleScottLocal :=
  (graphData _).not_regular _ Subset.rfl (graphData _).isOpen_core

theorem biconnectedSpace : BiconnectedSpace SwingleScottLocal :=
  (graphData _).biconnectedSpace _ Subset.rfl

theorem not_hasDispersionPoint : ¬HasDispersionPoint SwingleScottLocal :=
  (graphData _).not_hasDispersionPoint _ Subset.rfl

theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace SwingleScottLocal :=
  (graphData _).not_stronglyConnected _ (not_strong_graph _)

theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace SwingleScottLocal :=
  not_cm_local _ not_cm_sum

theorem t25Space : T25Space SwingleScottLocal := by
  let : T25Space (NaturalsContinuumPower ⊕ ScottArensSquare) :=
    t25Space_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  let := t25_graph (NaturalsContinuumPower ⊕ ScottArensSquare)
  infer_instance

theorem not_functionallyHausdorffSpace : ¬FunctionallyHausdorffSpace SwingleScottLocal :=
  fun h ↦ not_fh_graph _ (fun h' ↦ ScottArensSquare.not_functionallyHausdorffSpace
    (functionallyHausdorffSpace_sum_iff.mp h').2)
    (((graphData _).functionallyHausdorff_iff _).mp h)

end SwingleScottLocal

/-- The global dense-filter expansion with fibre Scott's square and the power of the naturals. -/
abbrev SwingleScottGlobal := Swingle.Global (NaturalsContinuumPower ⊕ ScottArensSquare)

namespace SwingleScottGlobal

theorem nonempty : Nonempty SwingleScottGlobal :=
  inferInstance

theorem nontrivial : Nontrivial SwingleScottGlobal :=
  inferInstance

theorem t2Space : T2Space SwingleScottGlobal :=
  inferInstance

theorem not_regularSpace : ¬RegularSpace SwingleScottGlobal :=
  (graphData _).not_regular univ (subset_univ _) isOpen_univ

theorem biconnectedSpace : BiconnectedSpace SwingleScottGlobal :=
  (graphData _).biconnectedSpace univ (subset_univ _)

theorem not_hasDispersionPoint : ¬HasDispersionPoint SwingleScottGlobal :=
  (graphData _).not_hasDispersionPoint univ (subset_univ _)

theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace SwingleScottGlobal :=
  (graphData _).not_stronglyConnected univ (not_strong_graph _)

theorem countablyMetacompactSpace : CountablyMetacompactSpace SwingleScottGlobal :=
  (graphData _).countablyMetacompactSpace

theorem t25Space : T25Space SwingleScottGlobal := by
  let : T25Space (NaturalsContinuumPower ⊕ ScottArensSquare) :=
    t25Space_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  let := t25_graph (NaturalsContinuumPower ⊕ ScottArensSquare)
  infer_instance

theorem not_functionallyHausdorffSpace : ¬FunctionallyHausdorffSpace SwingleScottGlobal :=
  fun h ↦ not_fh_graph _ (fun h' ↦ ScottArensSquare.not_functionallyHausdorffSpace
    (functionallyHausdorffSpace_sum_iff.mp h').2)
    (((graphData _).functionallyHausdorff_iff univ).mp h)

end SwingleScottGlobal

/-- The local dense-filter expansion with fibre the continuum power of the naturals. -/
abbrev SwinglePowerLocal := Swingle.Local NaturalsContinuumPower

namespace SwinglePowerLocal

theorem nonempty : Nonempty SwinglePowerLocal :=
  inferInstance

theorem nontrivial : Nontrivial SwinglePowerLocal :=
  inferInstance

theorem t2Space : T2Space SwinglePowerLocal :=
  inferInstance

theorem not_regularSpace : ¬RegularSpace SwinglePowerLocal :=
  (graphData _).not_regular _ Subset.rfl (graphData _).isOpen_core

theorem biconnectedSpace : BiconnectedSpace SwinglePowerLocal :=
  (graphData _).biconnectedSpace _ Subset.rfl

theorem not_hasDispersionPoint : ¬HasDispersionPoint SwinglePowerLocal :=
  (graphData _).not_hasDispersionPoint _ Subset.rfl

theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace SwinglePowerLocal :=
  (graphData _).not_stronglyConnected _ (not_strong_graph _)

theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace SwinglePowerLocal :=
  not_cm_local _ NaturalsPowerMetacompact.not_countablyMetacompactContinuum

theorem functionallyHausdorffSpace : FunctionallyHausdorffSpace SwinglePowerLocal :=
  ((graphData _).functionallyHausdorff_iff _).mpr (fh_graph _)

end SwinglePowerLocal

/-- The global dense-filter expansion with fibre the continuum power of the naturals. -/
abbrev SwinglePowerGlobal := Swingle.Global NaturalsContinuumPower

namespace SwinglePowerGlobal

theorem nonempty : Nonempty SwinglePowerGlobal :=
  inferInstance

theorem nontrivial : Nontrivial SwinglePowerGlobal :=
  inferInstance

theorem t2Space : T2Space SwinglePowerGlobal :=
  inferInstance

theorem not_regularSpace : ¬RegularSpace SwinglePowerGlobal :=
  (graphData _).not_regular univ (subset_univ _) isOpen_univ

theorem biconnectedSpace : BiconnectedSpace SwinglePowerGlobal :=
  (graphData _).biconnectedSpace univ (subset_univ _)

theorem not_hasDispersionPoint : ¬HasDispersionPoint SwinglePowerGlobal :=
  (graphData _).not_hasDispersionPoint univ (subset_univ _)

theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace SwinglePowerGlobal :=
  (graphData _).not_stronglyConnected univ (not_strong_graph _)

theorem countablyMetacompactSpace : CountablyMetacompactSpace SwinglePowerGlobal :=
  (graphData _).countablyMetacompactSpace

theorem functionallyHausdorffSpace : FunctionallyHausdorffSpace SwinglePowerGlobal :=
  ((graphData _).functionallyHausdorff_iff univ).mpr (fh_graph _)

end SwinglePowerGlobal

end TopologyByExample
