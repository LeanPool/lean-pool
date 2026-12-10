/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Dendrites
public import Mathlib.Topology.Order.Compact

/-!
# Intrinsic arcs and first-point gates in dendrites

The intersection of all connected sets containing two points is their
unique arc, with a singleton allowed when the endpoints coincide. These
intrinsic arcs give actual first-point gates onto a compact connected
subset, before continuity and finite-tree approximation are considered.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [TopologicalSpace X]

/-- The connected hull of two points, intrinsically specified without a parametrization. -/
def arcHull (a b : X) : Set X := ⋂₀ {S : Set X | IsPreconnected S ∧ a ∈ S ∧ b ∈ S}

/-- The first endpoint belongs to its intrinsic arc hull. -/
theorem left_mem_arcHull (a b : X) : a ∈ arcHull a b :=
  mem_sInter.mpr fun _ h ↦ h.2.1

/-- The second endpoint belongs to its intrinsic arc hull. -/
theorem right_mem_arcHull (a b : X) : b ∈ arcHull a b :=
  mem_sInter.mpr fun _ h ↦ h.2.2

/-- Every connected set containing the endpoints contains their intrinsic arc hull. -/
theorem arcHull_subset {a b : X} {S : Set X} (hS : IsPreconnected S) (ha : a ∈ S)
    (hb : b ∈ S) : arcHull a b ⊆ S := sInter_subset_of_mem ⟨hS, ha, hb⟩

/-- An intrinsic arc with equal endpoints is a singleton. -/
theorem arcHull_self (a : X) : arcHull a a = {a} :=
  (arcHull_subset isPreconnected_singleton rfl rfl).antisymm
    (singleton_subset_iff.mpr (left_mem_arcHull a a))

/-- Intrinsic arcs are symmetric in their endpoints. -/
theorem arcHull_comm (a b : X) : arcHull a b = arcHull b a := by
  unfold arcHull
  congr 1
  ext S
  simp only [mem_ofPred_eq, and_comm]

variable [T2Space X] [LocallyPathConnectedSpace X]

/-- In a space without circles, the range of an arc is the intrinsic hull of its endpoints. -/
theorem range_eq_arcHull (hX : NoSimpleClosedCurve X) {a b : X} (p : Path a b)
    (hp : Function.Injective p) : range p = arcHull a b := by
  apply Subset.antisymm
  · intro z hz
    apply mem_sInter.mpr
    intro S hS
    exact hX.arc_subset_of_isPreconnected hS.1 hS.2.1 hS.2.2 p hp hz
  · exact arcHull_subset (isPreconnected_range p.continuous) p.source_mem_range p.target_mem_range

variable [ArcConnectedSpace X] (hX : NoSimpleClosedCurve X)

include hX in
/-- Intrinsic arcs are compact. -/
theorem isCompact_arcHull (a b : X) : IsCompact (arcHull a b) := by
  by_cases hab : a = b
  · subst b
    rw [arcHull_self]
    exact isCompact_singleton
  · obtain ⟨p, hp⟩ := ArcConnectedSpace.exists_injective_path a b hab
    rw [← range_eq_arcHull hX p hp]
    exact isCompact_range p.continuous

include hX in
/-- Intrinsic arcs are connected, including singleton arcs. -/
theorem isPreconnected_arcHull (a b : X) : IsPreconnected (arcHull a b) := by
  by_cases hab : a = b
  · subst b
    rw [arcHull_self]
    exact isPreconnected_singleton
  · obtain ⟨p, hp⟩ := ArcConnectedSpace.exists_injective_path a b hab
    rw [← range_eq_arcHull hX p hp]
    exact isPreconnected_range p.continuous

include hX in
/-- The arc from the first to the third point lies in the two arcs through the middle point. -/
theorem arcHull_triangle_subset (a b c : X) : arcHull a c ⊆ arcHull a b ∪ arcHull b c :=
  arcHull_subset ((isPreconnected_arcHull hX a b).union b (right_mem_arcHull a b)
    (left_mem_arcHull b c) (isPreconnected_arcHull hX b c))
    (Or.inl (left_mem_arcHull a b)) (Or.inr (right_mem_arcHull b c))

include hX in
/-- Intrinsic arcs between points of an arc stay in that arc. -/
theorem arcHull_subset_arcHull {a b x y : X} (hx : x ∈ arcHull a b) (hy : y ∈ arcHull a b) :
    arcHull x y ⊆ arcHull a b := arcHull_subset (isPreconnected_arcHull hX a b) hx hy

/-- A gate is the sole point of a target set on the arc from the starting point to it. -/
def IsGate (K : Set X) (x p : X) : Prop := p ∈ K ∧ arcHull x p ∩ K = {p}

omit [T2Space X] [LocallyPathConnectedSpace X] [ArcConnectedSpace X] in
/-- A point already in the target set is its own gate. -/
theorem isGate_self {K : Set X} {x : X} (hx : x ∈ K) : IsGate K x x := by
  refine ⟨hx, ?_⟩
  rw [arcHull_self, singleton_inter_of_mem hx]

include hX in
/-- Connected target sets have at most one gate from a given point. -/
theorem IsGate.unique {K : Set X} (hK : IsPreconnected K) {x p q : X}
    (hp : IsGate K x p) (hq : IsGate K x q) : p = q := by
  have hKsub : arcHull p q ⊆ K := arcHull_subset hK hp.1 hq.1
  have hpair : arcHull p q ⊆ {p, q} := by
    intro z hz
    have htri := arcHull_triangle_subset hX p x q hz
    rcases htri with hzp | hzq
    · rw [arcHull_comm p x] at hzp
      have he : z = p := mem_singleton_iff.mp (hp.2 ▸ ⟨hzp, hKsub hz⟩)
      simp [he]
    · have he : z = q := mem_singleton_iff.mp (hq.2 ▸ ⟨hzq, hKsub hz⟩)
      simp [he]
  have hfinite := ((finite_singleton q).insert p).subset hpair
  have hsub := (isPreconnected_arcHull hX p q).isDiscrete_iff_subsingleton.mp hfinite.isDiscrete
  exact hsub (left_mem_arcHull p q) (right_mem_arcHull p q)

omit [T2Space X] [LocallyPathConnectedSpace X] in
/-- Every nonempty closed target set has a first gate along an arc to it. -/
theorem exists_gate {K : Set X} (hK : IsClosed K) (hne : K.Nonempty) (x : X) :
    ∃ p, IsGate K x p := by
  by_cases hx : x ∈ K
  · exact ⟨x, isGate_self hx⟩
  obtain ⟨y, hy⟩ := hne
  have hxy : x ≠ y := fun he ↦ hx (he ▸ hy)
  obtain ⟨γ, hγ⟩ := ArcConnectedSpace.exists_injective_path x y hxy
  let T : Set I := γ ⁻¹' K
  have hTc : IsCompact T := (hK.preimage γ.continuous).isCompact
  have hTne : T.Nonempty := ⟨1, by simpa [T] using hy⟩
  obtain ⟨t, ht⟩ := hTc.exists_isLeast hTne
  have hfirst : γ t ∈ K := ht.1
  have hprefix : arcHull x (γ t) ⊆ γ '' Icc 0 t :=
    arcHull_subset (isPreconnected_Icc.image γ γ.continuous.continuousOn)
      ⟨0, ⟨le_rfl, bot_le⟩, γ.source⟩ ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩
  refine ⟨γ t, hfirst, Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz, hzK⟩
    obtain ⟨u, hu, rfl⟩ := hprefix hz
    have htu : t ≤ u := ht.2 hzK
    exact mem_singleton_iff.mpr (congrArg γ (le_antisymm hu.2 htu))
  · exact singleton_subset_iff.mpr ⟨right_mem_arcHull x (γ t), hfirst⟩

end TopologyByExample.DendriteTheory
