/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.UniformConePaths
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Local properties of the uniform-height cone

Countable bases and local connectedness pass to the uniform-height cone.
The open positive part and the closed height-one copy reflect local path
connectedness and complete metrizability to the original space.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.UniformCone

variable {X : Type*} [TopologicalSpace X]

/-- The uniform-height cone over a second-countable space is second countable. -/
theorem secondCountableTopology [SecondCountableTopology X] :
    SecondCountableTopology (UniformCone X) := by
  let B := countableBasis (X × ConeHeight)
  let C : Set (Set (UniformCone X)) :=
    (fun U ↦ of '' U) '' B ∪ range (fun q : ℚ ↦ {z | height z < (q : ℝ)})
  have hC : C.Countable :=
    ((countable_countableBasis _).image _).union (countable_range _)
  apply IsTopologicalBasis.secondCountableTopology (b := C) _ hC
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro U hU
    rcases hU with ⟨V, hV, rfl⟩ | ⟨q, rfl⟩
    · exact isOpen_image_of ((isBasis_countableBasis _).isOpen hV)
    · exact isOpen_lt continuous_height continuous_const
  · intro z U hz hU
    cases z with
    | none =>
      obtain ⟨ε, hε, hstrip⟩ := exists_strip_subset (hU.mem_nhds hz)
      obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
      refine ⟨{z | height z < (q : ℝ)}, Or.inr ⟨q, rfl⟩, hq0, ?_⟩
      exact fun z hz ↦ hstrip (hz.trans hqε)
    | some p =>
      obtain ⟨V, hV, hp, hVU⟩ := (isBasis_countableBasis (X × ConeHeight)).isOpen_iff.mp
        (isOpen_iff U |>.mp hU |>.1) p hz
      exact ⟨of '' V, Or.inl ⟨V, hV, rfl⟩, ⟨p, hp, rfl⟩,
        image_subset_iff.mpr hVU⟩

/-- A regular Hausdorff second-countable space has a metrizable uniform-height cone. -/
theorem metrizableSpace [T2Space X] [RegularSpace X] [SecondCountableTopology X] :
    MetrizableSpace (UniformCone X) := by
  let := secondCountableTopology (X := X)
  infer_instance

/-- Every positive-height strip is connected through the apex. -/
theorem isPreconnected_strip {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected {z : UniformCone X | height z < ε} := by
  apply isPreconnected_of_forall apex
  intro z hz
  cases z with
  | none =>
    exact ⟨{apex}, singleton_subset_iff.mpr hε, mem_singleton _, mem_singleton _,
      isPreconnected_singleton⟩
  | some p =>
    let t : unitInterval := ⟨p.2.val, p.2.property.1.le, p.2.property.2⟩
    have ht : radial p.1 t = of p := by
      simp only [radial, t, dite_eq_left p.2.property.1]
    refine ⟨radial p.1 '' Icc (0 : unitInterval) t, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      change height (radial p.1 s) < ε
      rw [height_radial]
      exact (show (s : ℝ) ≤ p.2.val from hs.2).trans_lt hz
    · exact ⟨0, ⟨le_rfl, unitInterval.nonneg t⟩, radial_zero _⟩
    · exact ⟨t, ⟨unitInterval.nonneg t, le_rfl⟩, ht⟩
    · exact isPreconnected_Icc.image _ (continuous_radial _).continuousOn

/-- Local connectedness passes to the uniform-height cone. -/
theorem locallyConnectedSpace [LocallyConnectedSpace X] :
    LocallyConnectedSpace (UniformCone X) := by
  let : LocallyPathConnectedSpace ConeHeight :=
    (convex_Ioc (0 : ℝ) 1).locallyPathConnectedSpace
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro z U hU
  cases z with
  | none =>
    obtain ⟨ε, hε, hs⟩ := exists_strip_subset hU
    exact ⟨{z | height z < ε}, strip_mem_nhds hε, isPreconnected_strip hε, hs⟩
  | some p =>
    have hp : of ⁻¹' U ∈ 𝓝 p := (continuous_of.tendsto p).eventually hU
    obtain ⟨V, hV, hc, hs⟩ :=
      locallyConnectedSpace_iff_connected_subsets.mp
        (inferInstance : LocallyConnectedSpace (X × ConeHeight)) p _ hp
    refine ⟨of '' V, ?_, hc.image _ continuous_of.continuousOn, image_subset_iff.mpr hs⟩
    change of '' V ∈ 𝓝 (of p)
    rw [← isOpenEmbedding_of.map_nhds_eq p]
    exact Filter.image_mem_map hV

/-- Local path connectedness of the cone forces local path connectedness of its base. -/
theorem locallyPathConnectedSpace_of [LocallyPathConnectedSpace (UniformCone X)] :
    LocallyPathConnectedSpace X := by
  let : LocallyPathConnectedSpace (X × ConeHeight) :=
    isOpenEmbedding_of.locallyPathConnectedSpace
  let : Nonempty ConeHeight := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
  exact ((isOpenMap_fst (X := X) (Y := ConeHeight)).isQuotientMap
    continuous_fst Prod.fst_surjective).locallyPathConnectedSpace

/-- Complete metrizability of the cone passes to its closed height-one copy. -/
theorem isCompletelyMetrizableSpace_of [IsCompletelyMetrizableSpace (UniformCone X)] :
    IsCompletelyMetrizableSpace X :=
  isClosedEmbedding_base.IsCompletelyMetrizableSpace

end TopologyByExample.UniformCone
