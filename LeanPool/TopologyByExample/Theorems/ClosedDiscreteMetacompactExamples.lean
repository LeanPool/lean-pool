/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PerfectMetacompact
public import LeanPool.TopologyByExample.Spaces.RationalSequence
public import LeanPool.TopologyByExample.Spaces.StrongUltrafilter
public import LeanPool.TopologyByExample.Spaces.RealExtensions

/-!
# Countable metacompactness from a closed discrete remainder

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology TopologicalSpace
namespace TopologyByExample

/-- The rational sequence space is countably metacompact. -/
theorem RationalSequence.countablyMetacompactSpace : CountablyMetacompactSpace RationalSequence :=
  countablyMetacompactSpace_of_closed_discrete_countable_compl
    isClosed_irrationals isDiscrete_irrationals countable_compl_irrationals

/-- The strong ultrafilter space is countably metacompact. -/
theorem StrongUltrafilter.countablyMetacompactSpace :
    CountablyMetacompactSpace StrongUltrafilter := by
  let : TotallySeparatedSpace StrongUltrafilter := StrongUltrafilter.totallySeparatedSpace
  have hc : IsClosed (range StrongUltrafilter.free) :=
    isOpen_compl_iff.mp fun F hF ↦ absurd ⟨F, rfl⟩ hF
  have hd : IsDiscrete (range StrongUltrafilter.free) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
    rintro _ ⟨F, rfl⟩
    refine ⟨_, StrongUltrafilter.isOpen_insert_free_range_nat F, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, G, rfl⟩
      rcases hy with hy | ⟨n, hn⟩
      · exact hy
      · exact absurd hn (StrongUltrafilter.nat_ne_free n G)
    · rintro rfl
      exact ⟨mem_insert _ _, F, rfl⟩
  apply countablyMetacompactSpace_of_closed_discrete_countable_compl hc hd
  apply (countable_range StrongUltrafilter.nat).mono
  intro x hx
  cases x with
  | inl n => exact ⟨n, rfl⟩
  | inr F => exact (hx ⟨F, rfl⟩).elim

/-- Pointed extensions over a countable set are countably metacompact. -/
theorem PointedExtension.countablyMetacompactSpace {D : Set ℝ} (hD : D.Countable) :
    CountablyMetacompactSpace (PointedExtension D) := by
  let : T2Space (PointedExtension D) :=
    T2Space.of_injective_continuous toReal.injective continuous_toReal
  have hc : IsClosed (toReal ⁻¹' Dᶜ : Set (PointedExtension D)) :=
    isOpen_preimage.isClosed_compl
  have hd : IsDiscrete (toReal ⁻¹' Dᶜ : Set (PointedExtension D)) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy ↦
      ⟨_, isOpen_preimage_insert (x := toReal y) isOpen_univ (mem_univ _), ?_⟩
    refine Subset.antisymm (fun z ⟨hz, hzc⟩ ↦ ?_) (singleton_subset_iff.mpr ⟨by simp, hy⟩)
    rcases hz with hz | hz
    · exact toReal.injective hz
    · exact absurd hz.1 hzc
  apply countablyMetacompactSpace_of_closed_discrete_countable_compl hc hd
  simpa only [← preimage_compl, compl_compl] using hD.preimage toReal.injective

/-- The pointed rational extension is countably metacompact. -/
theorem PointedRationalExtension.countablyMetacompactSpace :
    CountablyMetacompactSpace PointedRationalExtension :=
  PointedExtension.countablyMetacompactSpace (countable_range _)

/-- The rational extension of the plane is countably metacompact. -/
theorem RationalExtensionPlane.countablyMetacompactSpace :
    CountablyMetacompactSpace RationalExtensionPlane := by
  let : T2Space RationalExtensionPlane :=
    T2Space.of_injective_continuous toPlane.injective continuous_toPlane
  have hc : IsClosed (toPlane ⁻¹' rationalPointsᶜ : Set RationalExtensionPlane) :=
    isOpen_preimage_rationalPoints.isClosed_compl
  have hd : IsDiscrete (toPlane ⁻¹' rationalPointsᶜ : Set RationalExtensionPlane) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy ↦
      ⟨_, isOpen_preimage_insert (x := toPlane y) isOpen_univ (mem_univ _), ?_⟩
    refine Subset.antisymm (fun z ⟨hz, hzc⟩ ↦ ?_) (singleton_subset_iff.mpr ⟨by simp, hy⟩)
    rcases hz with hz | hz
    · exact toPlane.injective hz
    · exact absurd hz.1 hzc
  apply countablyMetacompactSpace_of_closed_discrete_countable_compl hc hd
  simpa only [← preimage_compl, compl_compl] using
    countable_rationalPoints.preimage toPlane.injective

end TopologyByExample
