/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SpecialPoints
public import LeanPool.TopologyByExample.Theorems.ParovicenkoConditions
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.NhdsSet

/-!
# P-sets and closed maps

A P-set has a neighborhood filter closed under countable intersections.
Closed continuous maps identify the neighborhood filter of a fibre with
the inverse image of the neighborhood filter of its image point.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace
namespace TopologyByExample.SpecialPoints

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A P-set is a set whose neighborhoods are closed under countable intersections. -/
def IsPSet (F : Set X) : Prop := CountableInterFilter (𝓝ˢ F)

/-- The fibre of a closed continuous map over a P-point is a P-set. -/
theorem IsPPoint.isPSet_fibre {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    {p : Y} (hp : IsPPoint p) : IsPSet (f ⁻¹' {p}) := by
  let : CountableInterFilter (𝓝 p) := hp
  change CountableInterFilter (𝓝ˢ (f ⁻¹' {p}))
  rw [← hf.comap_nhds_eq hc p]
  infer_instance

/-- A closed continuous surjection sends a P-set fibre to a P-point. -/
theorem IsPSet.isPPoint_image {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    (hs : Function.Surjective f) {p : Y} (hp : IsPSet (f ⁻¹' {p})) : IsPPoint p := by
  let : CountableInterFilter (𝓝ˢ (f ⁻¹' {p})) := hp
  have he : map f (𝓝ˢ (f ⁻¹' {p})) = 𝓝 p := by
    rw [← hf.comap_nhds_eq hc p, map_comap_of_surjective hs]
  change CountableInterFilter (𝓝 p)
  rw [← he]
  infer_instance

/-- A compact P-set avoiding countably many clopens has a clopen neighborhood avoiding all. -/
theorem IsPSet.exists_clopen_avoiding [ZeroDimensionalSpace X] {F : Set X}
    (hp : IsPSet F) (hF : IsCompact F) (A : ℕ → Clopens X)
    (ha : ∀ n, Disjoint F (A n : Set X)) :
    ∃ C : Clopens X, F ⊆ C ∧ Disjoint (C : Set X) (⋃ n, (A n : Set X)) := by
  let : CountableInterFilter (𝓝ˢ F) := hp
  have hn : (⋂ n, (A n : Set X)ᶜ) ∈ 𝓝ˢ F :=
    countable_iInter_mem.mpr fun n ↦
      (A n).isClopen.compl.isOpen.mem_nhdsSet.mpr (ha n).subset_compl_right
  obtain ⟨O, hO, hFO, hOs⟩ := mem_nhdsSet_iff_exists.mp hn
  obtain ⟨C, hFC, hCO⟩ := ClopenPatterns.exists_clopen_between hF hO hFO
  refine ⟨C, hFC, disjoint_left.mpr ?_⟩
  intro x hx hxu
  obtain ⟨n, hn⟩ := mem_iUnion.mp hxu
  exact (mem_iInter.mp (hOs (hCO hx)) n) hn

end TopologyByExample.SpecialPoints
