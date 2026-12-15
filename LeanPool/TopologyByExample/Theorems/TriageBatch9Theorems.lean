/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import LeanPool.TopologyByExample.Spaces.RealsContinuumPower
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties
public import LeanPool.TopologyByExample.Theorems.SmallClasses

/-!
# Triage batch 9 theorems

Formalizations resolving implication candidates from open-problem triage batch 9:

* `TopologyByExample.realsContinuumPower_admitsTopologicalGroupStructure`: the continuum power
  `ℝ^I` admits a topological group structure (coordinatewise addition), refuting that Hausdorff
  topological groups (or homogeneous/bihomogeneous/open-orbit/finitely-many-orbit Hausdorff spaces)
  are metrizable.
* `TopologyByExample.almostDiscrete_not_openOrbits`: an almost discrete space does not have open
  autohomeomorphism orbits (its unique non-isolated point is fixed by every autohomeomorphism).
* `TopologyByExample.almostDiscrete_hfpp`: an almost discrete space has the homeomorphism
  fixed-point property.
* `TopologyByExample.t0_bihomogeneous_t1`: every `T₀` bihomogeneous space is `T₁`.
* `TopologyByExample.sum_compactOpenHomeoGroup_reflects_left` and
  `TopologyByExample.sum_compactOpenHomeoGroup_reflects_right`: disjoint sum unconditionally
  reflects having a compact-open topological homeomorphism group to both summands.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

universe u v

/-- The continuum power of the real line `ℝ^[0,1]` admits a topological group structure via
coordinatewise addition. -/
theorem realsContinuumPower_admitsTopologicalGroupStructure :
    AdmitsTopologicalGroupStructure RealsContinuumPower := by
  let : Group RealsContinuumPower := inferInstanceAs (Group (Multiplicative RealsContinuumPower))
  have htop : IsTopologicalGroup RealsContinuumPower :=
    { continuous_mul := continuous_add (M := RealsContinuumPower)
      continuous_inv := continuous_neg (G := RealsContinuumPower) }
  exact ⟨⟨inferInstance, htop⟩⟩

/-- Every autohomeomorphism of an almost discrete space fixes its unique non-isolated point, so
that point's orbit is a non-open singleton; hence no almost discrete space has open orbits. -/
theorem almostDiscrete_not_openOrbits {X : Type u} [TopologicalSpace X] [AlmostDiscreteSpace X] :
    ¬ OpenOrbitsSpace X := by
  intro hopen
  obtain ⟨p, hp, hiso⟩ := AlmostDiscreteSpace.exists_not_isOpen_singleton (X := X)
  have horb : {y : X | ∃ h : X ≃ₜ X, h p = y} = {p} := by
    ext y
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h, rfl⟩
      by_contra hne
      have hopen_hp : IsOpen ({h p} : Set X) := hiso (h p) hne
      have hpre : h ⁻¹' {h p} = {p} := by
        ext z
        simp [h.injective.eq_iff]
      exact hp (hpre ▸ hopen_hp.preimage h.continuous)
    · rintro rfl
      exact ⟨Homeomorph.refl X, rfl⟩
  exact hp (horb ▸ OpenOrbitsSpace.out p)

/-- Every autohomeomorphism of an almost discrete space fixes its unique non-isolated point, so
every almost discrete space has the homeomorphism fixed-point property. -/
theorem almostDiscrete_hfpp {X : Type u} [TopologicalSpace X] [AlmostDiscreteSpace X] :
    HomeomorphismFixedPointProperty X := by
  obtain ⟨p, hp, hiso⟩ := AlmostDiscreteSpace.exists_not_isOpen_singleton (X := X)
  refine ⟨fun h ↦ ⟨p, ?_⟩⟩
  by_contra hne
  have hopen_hp : IsOpen ({h p} : Set X) := hiso (h p) hne
  have hpre : h ⁻¹' {h p} = {p} := by
    ext z
    simp [h.injective.eq_iff]
  exact hp (hpre ▸ hopen_hp.preimage h.continuous)

/-- Every `T₀` bihomogeneous space is `T₁`: if `x` lies in the closure of `{y}`, swapping `x` and
`y` by an autohomeomorphism puts `y` in the closure of `{x}`, whence `x = y` by `T₀`. -/
theorem t0_bihomogeneous_t1 {X : Type u} [TopologicalSpace X] [T0Space X] [BihomogeneousSpace X] :
    T1Space X := by
  rw [t1Space_iff_specializes_imp_eq]
  intro x y hxy
  obtain ⟨h, hxy_map, hyx_map⟩ := BihomogeneousSpace.out x y
  have hyx : y ⤳ x := by
    simpa [hxy_map, hyx_map] using hxy.map h.continuous
  exact (hxy.antisymm hyx).eq

private theorem sum_embedLeft_isInducing {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] :
    let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
    let : TopologicalSpace ((X ⊕ Y) ≃ₜ (X ⊕ Y)) := compactOpenHomeoTopology (X ⊕ Y)
    IsInducing (fun f : X ≃ₜ X ↦ f.sumCongr (Homeomorph.refl Y)) := by
  let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  let : TopologicalSpace ((X ⊕ Y) ≃ₜ (X ⊕ Y)) := compactOpenHomeoTopology (X ⊕ Y)
  have hcont : Continuous (fun f : X ≃ₜ X ↦ f.sumCongr (Homeomorph.refl Y)) := by
    rw [continuous_induced_rng]
    change Continuous (fun f : X ≃ₜ X ↦ (f.sumCongr (Homeomorph.refl Y)).asContinuousMap)
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hK, U, hUo, rfl⟩
    have hK1 : IsCompact (Sum.inl ⁻¹' K) := IsClosedEmbedding.inl.isCompact_preimage hK
    have hU1 : IsOpen (Sum.inl ⁻¹' U) := hUo.preimage continuous_inl
    by_cases hY : MapsTo (id : Y → Y) (Sum.inr ⁻¹' K) (Sum.inr ⁻¹' U)
    · have heq : (fun f : X ≃ₜ X ↦ (f.sumCongr (Homeomorph.refl Y)).asContinuousMap) ⁻¹'
            {k : C(X ⊕ Y, X ⊕ Y) | MapsTo k K U} =
          Homeomorph.asContinuousMap ⁻¹'
            {f : C(X, X) | MapsTo f (Sum.inl ⁻¹' K) (Sum.inl ⁻¹' U)} := by
        ext f
        simp only [mem_preimage, mem_ofPred_eq, MapsTo, Homeomorph.coe_asContinuousMap]
        constructor
        · intro hf x hx
          exact hf hx
        · intro hf z hz
          cases z with
          | inl x => exact hf hz
          | inr y => exact hY hz
      rw [heq]
      exact (ContinuousMap.isOpen_setOfPred_mapsTo hK1 hU1).preimage continuous_induced_dom
    · have heq : (fun f : X ≃ₜ X ↦ (f.sumCongr (Homeomorph.refl Y)).asContinuousMap) ⁻¹'
            {k : C(X ⊕ Y, X ⊕ Y) | MapsTo k K U} = ∅ := by
        ext f
        simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hf
        exact hY fun y hy ↦ hf hy
      rw [heq]
      exact isOpen_empty
  refine ⟨le_antisymm hcont.le_induced ?_⟩
  change TopologicalSpace.induced (fun f : X ≃ₜ X ↦ f.sumCongr (Homeomorph.refl Y))
      (compactOpenHomeoTopology (X ⊕ Y)) ≤
    TopologicalSpace.induced Homeomorph.asContinuousMap ContinuousMap.compactOpen
  rw [ContinuousMap.compactOpen_eq, induced_generateFrom_eq]
  refine le_generateFrom ?_
  rintro _ ⟨_, ⟨K, hK, U, hUo, rfl⟩, rfl⟩
  have hopen : IsOpen (Homeomorph.asContinuousMap ⁻¹'
      {k : C(X ⊕ Y, X ⊕ Y) | MapsTo k (Sum.inl '' K) (Sum.inl '' U)} : Set ((X ⊕ Y) ≃ₜ (X ⊕ Y))) :=
    (ContinuousMap.isOpen_setOfPred_mapsTo (hK.image continuous_inl)
      (IsOpenEmbedding.inl.isOpenMap U hUo)).preimage continuous_induced_dom
  refine ⟨_, hopen, ?_⟩
  ext f
  simp only [mem_preimage, mem_ofPred_eq, MapsTo, Homeomorph.coe_asContinuousMap]
  constructor
  · intro hf x hx
    obtain ⟨u, huU, huf⟩ := hf ⟨x, hx, rfl⟩
    exact (Sum.inl_injective huf) ▸ huU
  · rintro hf _ ⟨x, hx, rfl⟩
    exact ⟨f x, hf hx, rfl⟩

/-- Disjoint sum unconditionally reflects `CompactOpenHomeoGroup` to the left summand. -/
theorem sum_compactOpenHomeoGroup_reflects_left {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactOpenHomeoGroup (X ⊕ Y)] :
    CompactOpenHomeoGroup X := by
  let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  let : TopologicalSpace ((X ⊕ Y) ≃ₜ (X ⊕ Y)) := compactOpenHomeoTopology (X ⊕ Y)
  have hind := sum_embedLeft_isInducing (X := X) (Y := Y)
  let emb : (X ≃ₜ X) → ((X ⊕ Y) ≃ₜ (X ⊕ Y)) := fun f ↦ f.sumCongr (Homeomorph.refl Y)
  refine ⟨?_, ?_⟩
  · rw [hind.continuous_iff]
    have hcomp : Continuous (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ (emb p.1).trans (emb p.2)) :=
      CompactOpenHomeoGroup.continuous_comp.comp (hind.continuous.prodMap hind.continuous)
    convert hcomp using 1
    funext ⟨f, g⟩
    ext z
    cases z <;> rfl
  · rw [hind.continuous_iff]
    have hsymm : Continuous (fun f : X ≃ₜ X ↦ (emb f).symm) :=
      CompactOpenHomeoGroup.continuous_symm.comp hind.continuous
    convert hsymm using 1
    funext f
    ext z
    cases z <;> rfl

/-- Disjoint sum unconditionally reflects `CompactOpenHomeoGroup` to the right summand. -/
theorem sum_compactOpenHomeoGroup_reflects_right {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactOpenHomeoGroup (X ⊕ Y)] :
    CompactOpenHomeoGroup Y := by
  have : CompactOpenHomeoGroup (Y ⊕ X) :=
    (TopologyByExample.Homeomorph.compactOpenHomeoGroup_iff (Homeomorph.sumComm X Y)).1
      inferInstance
  exact sum_compactOpenHomeoGroup_reflects_left (X := Y) (Y := X)

end TopologyByExample
