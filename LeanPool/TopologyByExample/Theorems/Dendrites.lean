/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.UniqueArcs
public import LeanPool.TopologyByExample.Theorems.MonotoneInverseLimits
public import LeanPool.TopologyByExample.Theorems.HahnMazurkiewicz

/-!
# Dendrites and monotone inverse limits

For Peano continua, containing no simple closed curve is equivalent to
hereditary unicoherence. The forward implication is proved through uniqueness
of arcs and connected components of punctured open sets. Consequently inverse
limits of dendrites with monotone bonding maps are dendrites, whether or not
the bonding maps are onto.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- Connected subsets contain the arc between any two of their points when the ambient space
is locally path connected and contains no simple closed curve. -/
theorem NoSimpleClosedCurve.arc_subset_of_isPreconnected {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyPathConnectedSpace X] (hX : NoSimpleClosedCurve X)
    {S : Set X} (hS : IsPreconnected S) {a b : X} (ha : a ∈ S) (hb : b ∈ S)
    (p : Path a b) (hp : Function.Injective p) : range p ⊆ S := by
  have hab : a ≠ b := by
    intro he
    have he' := hp (p.source.trans (he.trans p.target.symm))
    exact zero_ne_one he'
  intro z hz
  by_contra hzS
  have hsub : S ⊆ ({z} : Set X)ᶜ := by
    intro y hy he
    exact hzS ((mem_singleton_iff.mp he) ▸ hy)
  let K := connectedComponentIn ({z}ᶜ) a
  have hSK : S ⊆ K := hS.subset_connectedComponentIn ha hsub
  have hKo : IsOpen K := isClosed_singleton.isOpen_compl.connectedComponentIn
  have hKconn : IsConnected K := isConnected_connectedComponentIn_iff.mpr (hsub ha)
  obtain ⟨q, hq⟩ := (hKo.isConnected_iff_isPathConnected.mp hKconn).joinedIn
    a (hSK ha) b (hSK hb)
  obtain ⟨r, hr, hrq⟩ := PathLoopErasure.path_contains_injective q hab
  have hzr : z ∈ range r := (hX.range_eq p r hp hr) ▸ hz
  obtain ⟨t, ht⟩ := hrq hzr
  have hzK : z ∈ K := ht ▸ hq t
  exact (connectedComponentIn_subset ({z}ᶜ) a hzK) (mem_singleton z)

/-- In a locally path connected arc-connected space without simple closed curves,
intersections of arbitrary connected subsets are connected. -/
theorem NoSimpleClosedCurve.isPreconnected_inter {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyPathConnectedSpace X] [ArcConnectedSpace X]
    (hX : NoSimpleClosedCurve X) {A B : Set X} (hA : IsPreconnected A)
    (hB : IsPreconnected B) : IsPreconnected (A ∩ B) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    exact ⟨{x}, singleton_subset_iff.mpr hx, mem_singleton x, mem_singleton x,
      isPreconnected_singleton⟩
  · obtain ⟨p, hp⟩ := ArcConnectedSpace.exists_injective_path x y hxy
    exact ⟨range p, subset_inter
      (hX.arc_subset_of_isPreconnected hA hx.1 hy.1 p hp)
      (hX.arc_subset_of_isPreconnected hB hx.2 hy.2 p hp),
      p.source_mem_range, p.target_mem_range, isPreconnected_range p.continuous⟩

/-- A Peano continuum without simple closed curves is hereditarily unicoherent. -/
theorem NoSimpleClosedCurve.hereditarilyUnicoherentSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    (hX : NoSimpleClosedCurve X) : HereditarilyUnicoherentSpace X := by
  let := metrizableSpaceMetric X
  let : LocallyPathConnectedSpace X := LocallyConnectedPaths.locallyPathConnectedSpace
  let : ArcConnectedSpace X := Peano.arcConnectedSpace
  intro A B _ hA _ hB
  exact hX.isPreconnected_inter hA hB

/-- For compact connected metrizable locally connected spaces, HUC means no simple closed curve. -/
theorem hereditarilyUnicoherentSpace_iff_noSimpleClosedCurve {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X] :
    HereditarilyUnicoherentSpace X ↔ NoSimpleClosedCurve X :=
  ⟨HereditarilyUnicoherentSpace.noSimpleClosedCurve,
    NoSimpleClosedCurve.hereditarilyUnicoherentSpace⟩

/-- A dendrite is a Peano continuum containing no simple closed curve; a singleton is allowed. -/
def DendriteSpace (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ MetrizableSpace X ∧ ConnectedSpace X ∧
    LocallyConnectedSpace X ∧ NoSimpleClosedCurve X

/-- Subcontinua of dendrites are dendrites. -/
theorem DendriteSpace.subcontinuum {X : Type*} [TopologicalSpace X] (hX : DendriteSpace X)
    {K : Set X} (hKc : IsCompact K) (hK : IsConnected K) : DendriteSpace K := by
  rcases hX with ⟨hcomp, hmetric, hconn, hlc, hcircle⟩
  let := hcomp
  let := hmetric
  let := hconn
  let := hlc
  have hH := hcircle.hereditarilyUnicoherentSpace
  exact ⟨isCompact_iff_compactSpace.mp hKc, inferInstance,
    isConnected_iff_connectedSpace.mp hK, hH.locallyConnectedSpace_subtype hKc hK.isPreconnected,
    (hH.subtype K).noSimpleClosedCurve⟩

/-- Inverse limits of dendrites with monotone bonding maps are dendrites,
without onto assumptions. -/
theorem SequentialInverseLimit.dendriteSpace {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n, C(X (n + 1), X n)) (hX : ∀ n, DendriteSpace (X n))
    (hconn : ∀ n, HasConnectedFibers (f n)) : DendriteSpace (SequentialInverseLimit.Limit f) := by
  let : ∀ n, CompactSpace (X n) := fun n ↦ (hX n).1
  let : ∀ n, MetrizableSpace (X n) := fun n ↦ (hX n).2.1
  let : ∀ n, ConnectedSpace (X n) := fun n ↦ (hX n).2.2.1
  let : ∀ n, LocallyConnectedSpace (X n) := fun n ↦ (hX n).2.2.2.1
  have hH : ∀ n, HereditarilyUnicoherentSpace (X n) := fun n ↦
    (hX n).2.2.2.2.hereditarilyUnicoherentSpace
  exact ⟨inferInstance, inferInstance, inferInstance,
    SequentialInverseLimit.locallyConnectedSpace_of_monotone_nononto f hH hconn,
    (SequentialInverseLimit.hereditarilyUnicoherentSpace f hH).noSimpleClosedCurve⟩

end TopologyByExample
