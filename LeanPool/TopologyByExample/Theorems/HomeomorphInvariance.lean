/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties

/-!
# Invariance of properties under homeomorphism

Every topological property is, by definition, preserved by homeomorphisms. This file records the
fact, in one uniform shape, for each property the project studies: for a homeomorphism
`e : X ≃ₜ Y`, the space `X` has the property if and only if `Y` does. Most statements follow from
Mathlib's results on embeddings, quotient maps or homeomorphisms; the properties stated by a
formula (countable chain condition, countable extent, limit point compactness, ω-boundedness) and
the two orderability properties are transported by hand.

The file also shows that a space with at most one point is homeomorphic to the empty space or to
the one-point space.

## Main statements

* `TopologyByExample.Homeomorph.compactSpace_iff`, `TopologyByExample.Homeomorph.t2Space_iff`,
  and so on: each property is invariant under homeomorphism.
* `TopologyByExample.Homeomorph.linearlyOrderable_iff`,
  `TopologyByExample.Homeomorph.completeLinearlyOrderable_iff`: carrying the order along the
  homeomorphism shows that being (completely) linearly orderable is invariant.
* `TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton`: a space with at most one
  point is homeomorphic to `Empty` or to `Unit`.
* `TopologyByExample.Homeomorph.functionallyHausdorffSpace_iff` and its relatives: the further
  properties (functional Hausdorffness, semiregularity, pseudocompactness, ...) are invariant too.

## Tags

homeomorphism, topological property, invariance

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology Cardinal

namespace TopologyByExample

namespace Homeomorph

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Compactness is invariant under homeomorphism. -/
theorem compactSpace_iff (e : X ≃ₜ Y) : CompactSpace X ↔ CompactSpace Y :=
  ⟨fun _ ↦ e.symm.isClosedEmbedding.compactSpace, fun _ ↦ e.isClosedEmbedding.compactSpace⟩

/-- If `e.symm` is strictly monotone for linear orders on `X` and `Y` and `X` carries its order
topology, then so does `Y`. -/
private theorem orderTopology_of_strictMono [LinearOrder X] [OrderTopology X] [LinearOrder Y]
    (e : X ≃ₜ Y) (he : StrictMono e.symm) : OrderTopology Y := by
  refine ⟨?_⟩
  rw [e.symm.isInducing.eq_induced]
  refine he.induced_topology_eq_preorder ?_
  rw [e.symm.surjective.range_eq]
  exact ordConnected_univ

private theorem linearlyOrderable_of (e : X ≃ₜ Y)
    (h : ∃ o : LinearOrder X, letI := o; OrderTopology X) :
    ∃ o : LinearOrder Y, letI := o; OrderTopology Y := by
  obtain ⟨o, ho⟩ := h
  classical
  let : LinearOrder Y := e.symm.toEquiv.linearOrder
  exact ⟨_, orderTopology_of_strictMono e fun _ _ h ↦ h⟩

/-- Being linearly orderable (carrying the order topology of some linear order) is invariant under
homeomorphism. -/
theorem linearlyOrderable_iff (e : X ≃ₜ Y) :
    (∃ o : LinearOrder X, letI := o; OrderTopology X) ↔
      ∃ o : LinearOrder Y, letI := o; OrderTopology Y :=
  ⟨linearlyOrderable_of e, linearlyOrderable_of e.symm⟩

private theorem completeLinearlyOrderable_of (e : X ≃ₜ Y)
    (h : ∃ o : CompleteLinearOrder X, letI := o; OrderTopology X) :
    ∃ o : CompleteLinearOrder Y, letI := o; OrderTopology Y := by
  obtain ⟨o, ho⟩ := h
  classical
  let cl : CompleteLattice Y := e.symm.toEquiv.completeLattice
  let lo : LinearOrder Y := e.symm.toEquiv.linearOrder
  let o' : CompleteLinearOrder Y := { cl, lo, LinearOrder.toBiheytingAlgebra Y with }
  exact ⟨o', orderTopology_of_strictMono e fun _ _ h ↦ h⟩

/-- Being completely linearly orderable (carrying the order topology of some complete linear
order) is invariant under homeomorphism. -/
theorem completeLinearlyOrderable_iff (e : X ≃ₜ Y) :
    (∃ o : CompleteLinearOrder X, letI := o; OrderTopology X) ↔
      ∃ o : CompleteLinearOrder Y, letI := o; OrderTopology Y :=
  ⟨completeLinearlyOrderable_of e, completeLinearlyOrderable_of e.symm⟩

/-- Complete normality is invariant under homeomorphism. -/
theorem completelyNormalSpace_iff (e : X ≃ₜ Y) :
    CompletelyNormalSpace X ↔ CompletelyNormalSpace Y :=
  ⟨fun _ ↦ e.symm.isInducing.completelyNormalSpace, fun _ ↦ e.isInducing.completelyNormalSpace⟩

/-- Complete regularity is invariant under homeomorphism. -/
theorem completelyRegularSpace_iff (e : X ≃ₜ Y) :
    CompletelyRegularSpace X ↔ CompletelyRegularSpace Y :=
  ⟨fun _ ↦ e.symm.isInducing.completelyRegularSpace, fun _ ↦ e.isInducing.completelyRegularSpace⟩

/-- Preconnectedness is invariant under homeomorphism. -/
theorem preconnectedSpace_iff (e : X ≃ₜ Y) : PreconnectedSpace X ↔ PreconnectedSpace Y :=
  ⟨fun _ ↦ e.surjective.denseRange.preconnectedSpace e.continuous,
    fun _ ↦ e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous⟩

private theorem countableChainCondition_of (e : X ≃ₜ Y)
    (h : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    (S : Set (Set Y)) (hS : ∀ s ∈ S, IsOpen s ∧ s.Nonempty) (hd : S.PairwiseDisjoint id) :
    S.Countable := by
  have hc : ((fun s ↦ e ⁻¹' s) '' S).Countable := by
    refine h _ ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨(hS s hs).1.preimage e.continuous,
        e.surjective.nonempty_preimage.2 (hS s hs).2⟩
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
      exact (hd hs ht fun hst ↦ hne (hst ▸ rfl)).preimage e
  convert hc.image (fun t ↦ e.symm ⁻¹' t)
  rw [image_image]
  simp [← preimage_comp]

/-- The countable chain condition (every family of pairwise disjoint nonempty open sets is
countable) is invariant under homeomorphism. -/
theorem countableChainCondition_iff (e : X ≃ₜ Y) :
    (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) ↔
      ∀ S : Set (Set Y), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
        S.Countable :=
  ⟨countableChainCondition_of e, countableChainCondition_of e.symm⟩

/-- A homeomorphism carries an accumulation point of the preimage of a set to an accumulation
point of the set. -/
private theorem accPt_apply (e : X ≃ₜ Y) {x : X} {s : Set Y} (h : AccPt x (𝓟 (e ⁻¹' s))) :
    AccPt (e x) (𝓟 s) := by
  rw [accPt_iff_frequently] at h ⊢
  rw [← e.map_nhds_eq, Filter.frequently_map]
  exact h.mono fun y hy ↦ ⟨e.injective.ne hy.1, hy.2⟩

private theorem countableExtent_of (e : X ≃ₜ Y)
    (h : ∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s)) (s : Set Y) (hs : ¬ s.Countable) :
    ∃ y, AccPt y (𝓟 s) := by
  have : ¬ (e ⁻¹' s).Countable := fun hc ↦ hs (by simpa using hc.image e)
  obtain ⟨x, hx⟩ := h _ this
  exact ⟨e x, accPt_apply e hx⟩

/-- Countable extent (every uncountable set has an accumulation point) is invariant under
homeomorphism. -/
theorem countableExtent_iff (e : X ≃ₜ Y) :
    (∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s)) ↔
      ∀ s : Set Y, ¬ s.Countable → ∃ y, AccPt y (𝓟 s) :=
  ⟨countableExtent_of e, countableExtent_of e.symm⟩

/-- Countability of the underlying set is invariant under homeomorphism. -/
theorem countable_iff (e : X ≃ₜ Y) : Countable X ↔ Countable Y :=
  ⟨fun _ ↦ e.symm.injective.countable, fun _ ↦ e.injective.countable⟩

/-- Countable compactness is invariant under homeomorphism. -/
theorem countablyCompactSpace_iff (e : X ≃ₜ Y) :
    CountablyCompactSpace X ↔ CountablyCompactSpace Y := by
  refine ⟨fun h ↦ ⟨?_⟩, fun h ↦ ⟨?_⟩⟩
  · rw [← e.surjective.range_eq, ← image_univ]
    exact h.isCountablyCompact_univ.image e.continuous
  · rw [← e.symm.surjective.range_eq, ← image_univ]
    exact h.isCountablyCompact_univ.image e.symm.continuous

/-- Discreteness is invariant under homeomorphism. -/
theorem discreteTopology_iff (e : X ≃ₜ Y) : DiscreteTopology X ↔ DiscreteTopology Y :=
  ⟨fun _ ↦ e.discreteTopology, fun _ ↦ e.symm.discreteTopology⟩

/-- Finiteness of the underlying set is invariant under homeomorphism. -/
theorem finite_iff (e : X ≃ₜ Y) : Finite X ↔ Finite Y :=
  ⟨fun _ ↦ .of_injective _ e.symm.injective, fun _ ↦ .of_injective _ e.injective⟩

/-- First countability is invariant under homeomorphism. -/
theorem firstCountableTopology_iff (e : X ≃ₜ Y) :
    FirstCountableTopology X ↔ FirstCountableTopology Y :=
  ⟨fun _ ↦ e.symm.isInducing.firstCountableTopology,
    fun _ ↦ e.isInducing.firstCountableTopology⟩

/-- Being a Fréchet–Urysohn space is invariant under homeomorphism. -/
theorem frechetUrysohnSpace_iff (e : X ≃ₜ Y) : FrechetUrysohnSpace X ↔ FrechetUrysohnSpace Y :=
  ⟨fun _ ↦ e.symm.isInducing.frechetUrysohnSpace, fun _ ↦ e.isInducing.frechetUrysohnSpace⟩

/-- Hereditary Lindelöfness is invariant under homeomorphism. -/
theorem hereditarilyLindelofSpace_iff (e : X ≃ₜ Y) :
    HereditarilyLindelofSpace X ↔ HereditarilyLindelofSpace Y := by
  refine ⟨fun _ ↦ ⟨fun t _ ↦ ?_⟩, fun _ ↦ ⟨fun t _ ↦ ?_⟩⟩
  · rw [← e.image_preimage t]
    exact (HereditarilyLindelofSpace.isLindelof _).image e.continuous
  · rw [← e.symm.image_preimage t]
    exact (HereditarilyLindelofSpace.isLindelof _).image e.symm.continuous

/-- Indiscreteness is invariant under homeomorphism. -/
theorem indiscreteTopology_iff (e : X ≃ₜ Y) : IndiscreteTopology X ↔ IndiscreteTopology Y :=
  ⟨fun _ ↦ e.symm.isInducing.indiscreteTopology, fun _ ↦ e.isInducing.indiscreteTopology⟩

private theorem limitPointCompact_of (e : X ≃ₜ Y)
    (h : ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s)) (s : Set Y) (hs : s.Infinite) :
    ∃ y, AccPt y (𝓟 s) := by
  have : (e ⁻¹' s).Infinite := fun hf ↦ hs (by simpa using hf.image e)
  obtain ⟨x, hx⟩ := h _ this
  exact ⟨e x, accPt_apply e hx⟩

/-- Limit point compactness (every infinite set has an accumulation point) is invariant under
homeomorphism. -/
theorem limitPointCompact_iff (e : X ≃ₜ Y) :
    (∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s)) ↔
      ∀ s : Set Y, s.Infinite → ∃ y, AccPt y (𝓟 s) :=
  ⟨limitPointCompact_of e, limitPointCompact_of e.symm⟩

/-- The Lindelöf property is invariant under homeomorphism. -/
theorem lindelofSpace_iff (e : X ≃ₜ Y) : LindelofSpace X ↔ LindelofSpace Y := by
  refine ⟨fun h ↦ ⟨?_⟩, fun h ↦ ⟨?_⟩⟩
  · rw [← e.surjective.range_eq, ← image_univ]
    exact h.isLindelof_univ.image e.continuous
  · rw [← e.symm.surjective.range_eq, ← image_univ]
    exact h.isLindelof_univ.image e.symm.continuous

/-- Local connectedness is invariant under homeomorphism. -/
theorem locallyConnectedSpace_iff (e : X ≃ₜ Y) :
    LocallyConnectedSpace X ↔ LocallyConnectedSpace Y :=
  ⟨fun _ ↦ e.symm.isOpenEmbedding.locallyConnectedSpace,
    fun _ ↦ e.isOpenEmbedding.locallyConnectedSpace⟩

/-- Local path connectedness is invariant under homeomorphism. -/
theorem locallyPathConnectedSpace_iff (e : X ≃ₜ Y) :
    LocallyPathConnectedSpace X ↔ LocallyPathConnectedSpace Y :=
  ⟨fun _ ↦ e.locallyPathConnectedSpace, fun _ ↦ e.symm.locallyPathConnectedSpace⟩

/-- Metrizability is invariant under homeomorphism. -/
theorem metrizableSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.MetrizableSpace X ↔ TopologicalSpace.MetrizableSpace Y :=
  ⟨fun _ ↦ e.symm.isEmbedding.metrizableSpace, fun _ ↦ e.isEmbedding.metrizableSpace⟩

/-- Normality is invariant under homeomorphism. -/
theorem normalSpace_iff (e : X ≃ₜ Y) : NormalSpace X ↔ NormalSpace Y :=
  ⟨fun _ ↦ e.normalSpace, fun _ ↦ e.symm.normalSpace⟩

private theorem omegaBounded_of (e : X ≃ₜ Y)
    (h : ∀ s : Set X, s.Countable → IsCompact (closure s)) (s : Set Y) (hs : s.Countable) :
    IsCompact (closure s) := by
  have hc : (e ⁻¹' s).Countable := by rw [← e.image_symm]; exact hs.image e.symm
  rw [← e.image_preimage s, ← e.image_closure]
  exact (h _ hc).image e.continuous

/-- Being ω-bounded (every countable set has compact closure) is invariant under
homeomorphism. -/
theorem omegaBounded_iff (e : X ≃ₜ Y) :
    (∀ s : Set X, s.Countable → IsCompact (closure s)) ↔
      ∀ s : Set Y, s.Countable → IsCompact (closure s) :=
  ⟨omegaBounded_of e, omegaBounded_of e.symm⟩

/-- Path preconnectedness (any two points are joined by a path) is invariant under
homeomorphism. -/
theorem pathPreconnectedSpace_iff (e : X ≃ₜ Y) :
    PathPreconnectedSpace X ↔ PathPreconnectedSpace Y :=
  pathPreconnectedSpace_congr e

/-- Perfect normality is invariant under homeomorphism. -/
theorem perfectlyNormalSpace_iff (e : X ≃ₜ Y) :
    PerfectlyNormalSpace X ↔ PerfectlyNormalSpace Y :=
  ⟨fun _ ↦ e.symm.isInducing.perfectlyNormalSpace, fun _ ↦ e.isInducing.perfectlyNormalSpace⟩

/-- The R₀ property is invariant under homeomorphism. -/
theorem r0Space_iff (e : X ≃ₜ Y) : R0Space X ↔ R0Space Y :=
  ⟨fun _ ↦ e.symm.isInducing.r0Space, fun _ ↦ e.isInducing.r0Space⟩

/-- Regularity is invariant under homeomorphism. -/
theorem regularSpace_iff (e : X ≃ₜ Y) : RegularSpace X ↔ RegularSpace Y :=
  ⟨fun _ ↦ e.symm.isInducing.regularSpace, fun _ ↦ e.isInducing.regularSpace⟩

/-- Second countability is invariant under homeomorphism. -/
theorem secondCountableTopology_iff (e : X ≃ₜ Y) :
    SecondCountableTopology X ↔ SecondCountableTopology Y :=
  ⟨fun _ ↦ e.symm.isInducing.secondCountableTopology,
    fun _ ↦ e.isInducing.secondCountableTopology⟩

/-- Separability is invariant under homeomorphism. -/
theorem separableSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.SeparableSpace X ↔ TopologicalSpace.SeparableSpace Y :=
  ⟨fun _ ↦ e.surjective.denseRange.separableSpace e.continuous,
    fun _ ↦ e.symm.surjective.denseRange.separableSpace e.symm.continuous⟩

/-- Being a sequential space is invariant under homeomorphism. -/
theorem sequentialSpace_iff (e : X ≃ₜ Y) : SequentialSpace X ↔ SequentialSpace Y :=
  ⟨fun _ ↦ e.isQuotientMap.sequentialSpace, fun _ ↦ e.symm.isQuotientMap.sequentialSpace⟩

/-- Sequential compactness is invariant under homeomorphism. -/
theorem seqCompactSpace_iff (e : X ≃ₜ Y) : SeqCompactSpace X ↔ SeqCompactSpace Y := by
  refine ⟨fun h ↦ ⟨?_⟩, fun h ↦ ⟨?_⟩⟩
  · rw [← e.surjective.range_eq, ← image_univ]
    exact h.isSeqCompact_univ.image e.continuous.seqContinuous
  · rw [← e.symm.surjective.range_eq, ← image_univ]
    exact h.isSeqCompact_univ.image e.symm.continuous.seqContinuous

/-- σ-compactness is invariant under homeomorphism. -/
theorem sigmaCompactSpace_iff (e : X ≃ₜ Y) : SigmaCompactSpace X ↔ SigmaCompactSpace Y :=
  ⟨fun _ ↦ e.symm.isClosedEmbedding.sigmaCompactSpace,
    fun _ ↦ e.isClosedEmbedding.sigmaCompactSpace⟩

/-- The T₀ property is invariant under homeomorphism. -/
theorem t0Space_iff (e : X ≃ₜ Y) : T0Space X ↔ T0Space Y :=
  ⟨fun _ ↦ e.t0Space, fun _ ↦ e.symm.t0Space⟩

/-- The T₁ property is invariant under homeomorphism. -/
theorem t1Space_iff (e : X ≃ₜ Y) : T1Space X ↔ T1Space Y :=
  ⟨fun _ ↦ e.t1Space, fun _ ↦ e.symm.t1Space⟩

/-- The Hausdorff property is invariant under homeomorphism. -/
theorem t2Space_iff (e : X ≃ₜ Y) : T2Space X ↔ T2Space Y :=
  ⟨fun _ ↦ e.t2Space, fun _ ↦ e.symm.t2Space⟩

/-- Total disconnectedness is invariant under homeomorphism. -/
theorem totallyDisconnectedSpace_iff (e : X ≃ₜ Y) :
    TotallyDisconnectedSpace X ↔ TotallyDisconnectedSpace Y := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [← e.symm.isEmbedding.isTotallyDisconnected_range, e.symm.surjective.range_eq]
    exact TotallyDisconnectedSpace.isTotallyDisconnected_univ
  · rw [← e.isEmbedding.isTotallyDisconnected_range, e.surjective.range_eq]
    exact TotallyDisconnectedSpace.isTotallyDisconnected_univ

private theorem totallySeparatedSpace_of (e : X ≃ₜ Y) [TotallySeparatedSpace X] :
    TotallySeparatedSpace Y := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro y y' hne
  obtain ⟨U, hU, hy, hy'⟩ :=
    exists_isClopen_of_totally_separated (e.symm.injective.ne hne)
  exact ⟨e.symm ⁻¹' U, hU.preimage e.symm.continuous, hy, hy'⟩

/-- Total separatedness is invariant under homeomorphism. -/
theorem totallySeparatedSpace_iff (e : X ≃ₜ Y) :
    TotallySeparatedSpace X ↔ TotallySeparatedSpace Y :=
  ⟨fun _ ↦ totallySeparatedSpace_of e, fun _ ↦ totallySeparatedSpace_of e.symm⟩

/-- The Urysohn (T₂½) property is invariant under homeomorphism. -/
theorem t25Space_iff (e : X ≃ₜ Y) : T25Space X ↔ T25Space Y :=
  ⟨fun _ ↦ e.t25Space, fun _ ↦ e.symm.t25Space⟩

/-- Weak local compactness is invariant under homeomorphism. -/
theorem weaklyLocallyCompactSpace_iff (e : X ≃ₜ Y) :
    WeaklyLocallyCompactSpace X ↔ WeaklyLocallyCompactSpace Y :=
  ⟨fun _ ↦ e.symm.isClosedEmbedding.weaklyLocallyCompactSpace,
    fun _ ↦ e.isClosedEmbedding.weaklyLocallyCompactSpace⟩

private theorem zeroDimensionalSpace_of (e : X ≃ₜ Y) [ZeroDimensionalSpace X] :
    ZeroDimensionalSpace Y := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.isOpen) ?_
  intro y U hy hU
  obtain ⟨V, hV, hyV, hVU⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (show e.symm y ∈ e.symm.symm ⁻¹' U from by simpa using hy) (hU.preimage e.continuous)
  refine ⟨e.symm ⁻¹' V, hV.preimage e.symm.continuous, hyV, fun z hz ↦ ?_⟩
  simpa using hVU hz

/-- Zero-dimensionality (a base of clopen sets) is invariant under homeomorphism. -/
theorem zeroDimensionalSpace_iff (e : X ≃ₜ Y) :
    ZeroDimensionalSpace X ↔ ZeroDimensionalSpace Y :=
  ⟨fun _ ↦ zeroDimensionalSpace_of e, fun _ ↦ zeroDimensionalSpace_of e.symm⟩

/-- Having at most one point is invariant under homeomorphism. -/
theorem subsingleton_iff (e : X ≃ₜ Y) : Subsingleton X ↔ Subsingleton Y :=
  e.toEquiv.subsingleton_congr

end Homeomorph

/-- A space with at most one point is homeomorphic to the empty space or to the one-point
space. -/
theorem nonempty_homeomorph_empty_or_unit_of_subsingleton (X : Type*) [TopologicalSpace X]
    [Subsingleton X] : Nonempty (X ≃ₜ Empty) ∨ Nonempty (X ≃ₜ Unit) := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
  · exact .inl ⟨Homeomorph.empty⟩
  · have : Unique X := uniqueOfSubsingleton x
    exact .inr ⟨Homeomorph.homeomorphOfUnique X Unit⟩

/-! ### Invariance of the further properties -/

section FurtherProperties

open TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace Homeomorph

private theorem functionallyHausdorffSpace_of (e : X ≃ₜ Y) [h : FunctionallyHausdorffSpace X] :
    FunctionallyHausdorffSpace Y := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨f, hx, hy⟩ := h.exists_continuousMap (e.symm x) (e.symm y) (e.symm.injective.ne hxy)
  exact ⟨f.comp e.symm.asContinuousMap, hx, hy⟩

/-- Being functionally Hausdorff is invariant under homeomorphism. -/
theorem functionallyHausdorffSpace_iff (e : X ≃ₜ Y) :
    FunctionallyHausdorffSpace X ↔ FunctionallyHausdorffSpace Y :=
  ⟨fun _ ↦ functionallyHausdorffSpace_of e, fun _ ↦ functionallyHausdorffSpace_of e.symm⟩

private theorem semiregularSpace_of (e : X ≃ₜ Y) [SemiregularSpace X] : SemiregularSpace Y := by
  rw [semiregularSpace_iff_isRegularOpen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hs ↦ IsRegularOpen.isOpen hs) ?_
  intro y U hy hU
  obtain ⟨V, hV, hyV, hVU⟩ :=
    (semiregularSpace_iff_isRegularOpen.1 ‹_›).exists_subset_of_mem_open
      (show e.symm y ∈ e ⁻¹' U by simpa using hy) (hU.preimage e.continuous)
  refine ⟨e.symm ⁻¹' V, (isRegularOpen_preimage e.symm).2 hV, hyV, fun z hz ↦ ?_⟩
  simpa using hVU hz

/-- Semiregularity is invariant under homeomorphism. -/
theorem semiregularSpace_iff (e : X ≃ₜ Y) : SemiregularSpace X ↔ SemiregularSpace Y :=
  ⟨fun _ ↦ semiregularSpace_of e, fun _ ↦ semiregularSpace_of e.symm⟩

private theorem pseudocompactSpace_of (e : X ≃ₜ Y) [h : PseudocompactSpace X] :
    PseudocompactSpace Y := by
  refine ⟨fun f ↦ ?_⟩
  have := h.bddAbove_and_bddBelow_range (f.comp e.asContinuousMap)
  rwa [ContinuousMap.coe_comp, Homeomorph.coe_asContinuousMap, e.surjective.range_comp] at this

/-- Pseudocompactness is invariant under homeomorphism. -/
theorem pseudocompactSpace_iff (e : X ≃ₜ Y) : PseudocompactSpace X ↔ PseudocompactSpace Y :=
  ⟨fun _ ↦ pseudocompactSpace_of e, fun _ ↦ pseudocompactSpace_of e.symm⟩

private theorem locallyRelativelyCompactSpace_of (e : X ≃ₜ Y)
    [h : LocallyRelativelyCompactSpace X] : LocallyRelativelyCompactSpace Y := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨U, hU, hy, hc⟩ := h.exists_isOpen_isCompact_closure (e.symm y)
  refine ⟨e '' U, e.isOpen_image.2 hU, ⟨e.symm y, hy, by simp⟩, ?_⟩
  rw [← e.image_closure]
  exact hc.image e.continuous

/-- Local relative compactness is invariant under homeomorphism. -/
theorem locallyRelativelyCompactSpace_iff (e : X ≃ₜ Y) :
    LocallyRelativelyCompactSpace X ↔ LocallyRelativelyCompactSpace Y :=
  ⟨fun _ ↦ locallyRelativelyCompactSpace_of e, fun _ ↦ locallyRelativelyCompactSpace_of e.symm⟩

/-- σ-local compactness (σ-compact and weakly locally compact) is invariant under
homeomorphism. -/
theorem sigmaLocallyCompact_iff (e : X ≃ₜ Y) :
    SigmaCompactSpace X ∧ WeaklyLocallyCompactSpace X ↔
      SigmaCompactSpace Y ∧ WeaklyLocallyCompactSpace Y :=
  and_congr (sigmaCompactSpace_iff e) (weaklyLocallyCompactSpace_iff e)

/-- Paracompactness is invariant under homeomorphism. -/
theorem paracompactSpace_iff (e : X ≃ₜ Y) : ParacompactSpace X ↔ ParacompactSpace Y :=
  e.paracompactSpace_iff

private theorem countablyParacompactSpace_of (e : X ≃ₜ Y) [h : CountablyParacompactSpace X] :
    CountablyParacompactSpace Y := by
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  obtain ⟨V, hVo, hV, hVf, hVU⟩ := h.locallyFinite_refinement ((fun u ↦ e ⁻¹' u) '' U)
    (hUc.image _) (by rintro _ ⟨u, hu, rfl⟩; exact (hUo u hu).preimage e.continuous)
    (eq_univ_of_forall fun x ↦ by
      obtain ⟨u, hu, hx⟩ := mem_sUnion.1 (hU ▸ mem_univ (e x) : e x ∈ ⋃₀ U)
      exact mem_sUnion.2 ⟨e ⁻¹' u, mem_image_of_mem _ hu, hx⟩)
  refine ⟨range fun v : V ↦ e.symm ⁻¹' (v : Set X), ?_, ?_,
    (hVf.preimage_continuous e.symm.continuous).on_range, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact (hVo v v.property).preimage e.symm.continuous
  · refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨v, hv, hy⟩ := mem_sUnion.1 (hV ▸ mem_univ (e.symm y) : e.symm y ∈ ⋃₀ V)
    exact mem_sUnion.2 ⟨_, ⟨⟨v, hv⟩, rfl⟩, hy⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVU v v.property
    exact ⟨u, hu, fun y hy ↦ by simpa using hvu hy⟩

/-- Countable paracompactness is invariant under homeomorphism. -/
theorem countablyParacompactSpace_iff (e : X ≃ₜ Y) :
    CountablyParacompactSpace X ↔ CountablyParacompactSpace Y :=
  ⟨fun _ ↦ countablyParacompactSpace_of e, fun _ ↦ countablyParacompactSpace_of e.symm⟩

/-- Hyperconnectedness (Mathlib's `PreirreducibleSpace`) is invariant under homeomorphism. -/
theorem preirreducibleSpace_iff (e : X ≃ₜ Y) : PreirreducibleSpace X ↔ PreirreducibleSpace Y :=
  ⟨fun _ ↦ e.surjective.preirreducibleSpace e.continuous,
    fun _ ↦ e.symm.surjective.preirreducibleSpace e.symm.continuous⟩

private theorem ultraconnectedSpace_of (e : X ≃ₜ Y) [h : UltraconnectedSpace X] :
    UltraconnectedSpace Y := by
  refine ⟨fun y y' ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := h.closure_inter_closure_nonempty (e.symm y) (e.symm y')
  rw [← specializes_iff_mem_closure] at hz hz'
  refine ⟨e z, ?_, ?_⟩
  · rw [← specializes_iff_mem_closure]
    simpa using hz.map e.continuous
  · rw [← specializes_iff_mem_closure]
    simpa using hz'.map e.continuous

/-- Ultraconnectedness is invariant under homeomorphism. -/
theorem ultraconnectedSpace_iff (e : X ≃ₜ Y) : UltraconnectedSpace X ↔ UltraconnectedSpace Y :=
  ⟨fun _ ↦ ultraconnectedSpace_of e, fun _ ↦ ultraconnectedSpace_of e.symm⟩

private theorem stronglyConnectedSpace_of (e : X ≃ₜ Y) [h : StronglyConnectedSpace X] :
    StronglyConnectedSpace Y := by
  refine ⟨fun f y y' ↦ ?_⟩
  have := h.apply_eq_apply (f.comp e.asContinuousMap) (e.symm y) (e.symm y')
  simpa using this

/-- Strong connectedness (every continuous real function is constant) is invariant under
homeomorphism. -/
theorem stronglyConnectedSpace_iff (e : X ≃ₜ Y) :
    StronglyConnectedSpace X ↔ StronglyConnectedSpace Y :=
  ⟨fun _ ↦ stronglyConnectedSpace_of e, fun _ ↦ stronglyConnectedSpace_of e.symm⟩

private theorem totallyPathDisconnectedSpace_of (e : X ≃ₜ Y)
    [h : TotallyPathDisconnectedSpace X] : TotallyPathDisconnectedSpace Y :=
  ⟨fun _ _ hyy' ↦ e.symm.injective (h.eq_of_joined _ _ (hyy'.map e.symm.continuous))⟩

/-- Total path disconnectedness is invariant under homeomorphism. -/
theorem totallyPathDisconnectedSpace_iff (e : X ≃ₜ Y) :
    TotallyPathDisconnectedSpace X ↔ TotallyPathDisconnectedSpace Y :=
  ⟨fun _ ↦ totallyPathDisconnectedSpace_of e, fun _ ↦ totallyPathDisconnectedSpace_of e.symm⟩

/-- Extremal disconnectedness is invariant under homeomorphism. -/
theorem extremallyDisconnected_iff (e : X ≃ₜ Y) :
    ExtremallyDisconnected X ↔ ExtremallyDisconnected Y :=
  ⟨fun _ ↦ extremallyDisconnected_of_homeo e, fun _ ↦ extremallyDisconnected_of_homeo e.symm⟩

/-- A point is an accumulation point of the preimage of a set under a homeomorphism if and only if
its image is an accumulation point of the set. -/
private theorem accPt_preimage_iff (e : X ≃ₜ Y) {x : X} {s : Set Y} :
    AccPt x (𝓟 (e ⁻¹' s)) ↔ AccPt (e x) (𝓟 s) := by
  rw [accPt_iff_frequently, accPt_iff_frequently, ← e.map_nhds_eq, Filter.frequently_map]
  simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, mem_preimage]

private theorem scatteredSpace_of (e : X ≃ₜ Y) [h : ScatteredSpace X] : ScatteredSpace Y := by
  refine ⟨fun s hs ↦ e.surjective.preimage_injective ?_⟩
  rw [preimage_empty]
  exact h.eq_empty_of_preperfect _ fun x hx ↦ accPt_preimage_iff e |>.2 (hs _ hx)

/-- Being scattered is invariant under homeomorphism. -/
theorem scatteredSpace_iff (e : X ≃ₜ Y) : ScatteredSpace X ↔ ScatteredSpace Y :=
  ⟨fun _ ↦ scatteredSpace_of e, fun _ ↦ scatteredSpace_of e.symm⟩

/-- Complete metrizability is invariant under homeomorphism. -/
theorem isCompletelyMetrizableSpace_iff (e : X ≃ₜ Y) :
    IsCompletelyMetrizableSpace X ↔ IsCompletelyMetrizableSpace Y :=
  ⟨fun _ ↦ e.symm.isClosedEmbedding.IsCompletelyMetrizableSpace,
    fun _ ↦ e.isClosedEmbedding.IsCompletelyMetrizableSpace⟩

/-- Being of second category in itself (not meagre in itself) is invariant under
homeomorphism. -/
theorem secondCategory_iff (e : X ≃ₜ Y) :
    ¬IsMeagre (univ : Set X) ↔ ¬IsMeagre (univ : Set Y) := by
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap
  · simpa using h.preimage_of_isOpenMap e.continuous e.isOpenMap

/-- Being a Baire space is invariant under homeomorphism. -/
theorem baireSpace_iff (e : X ≃ₜ Y) : BaireSpace X ↔ BaireSpace Y :=
  ⟨fun _ ↦ e.baireSpace, fun _ ↦ e.symm.baireSpace⟩

/-- Local compactness (Mathlib's `LocallyCompactSpace`: a base of compact neighbourhoods at every
point) is invariant under homeomorphism. -/
theorem locallyCompactSpace_iff (e : X ≃ₜ Y) : LocallyCompactSpace X ↔ LocallyCompactSpace Y :=
  ⟨fun _ ↦ e.symm.isOpenEmbedding.locallyCompactSpace,
    fun _ ↦ e.isOpenEmbedding.locallyCompactSpace⟩

private theorem hasIsolatedPoint_of (e : X ≃ₜ Y) [h : HasIsolatedPoint X] : HasIsolatedPoint Y :=
  let ⟨x, hx⟩ := h.exists_isOpen_singleton
  ⟨e x, by simpa using e.isOpen_image.2 hx⟩

/-- Having an isolated point is invariant under homeomorphism. -/
theorem hasIsolatedPoint_iff (e : X ≃ₜ Y) : HasIsolatedPoint X ↔ HasIsolatedPoint Y :=
  ⟨fun _ ↦ hasIsolatedPoint_of e, fun _ ↦ hasIsolatedPoint_of e.symm⟩

private theorem sequentiallyDiscreteSpace_of (e : X ≃ₜ Y) [h : SequentiallyDiscreteSpace X] :
    SequentiallyDiscreteSpace Y := by
  refine ⟨fun u y hu ↦ ?_⟩
  have := h.eventually_eq_of_tendsto (e.symm ∘ u) (e.symm y)
    ((e.symm.continuous.tendsto y).comp hu)
  exact this.mono fun n hn ↦ e.symm.injective hn

/-- Sequential discreteness is invariant under homeomorphism. -/
theorem sequentiallyDiscreteSpace_iff (e : X ≃ₜ Y) :
    SequentiallyDiscreteSpace X ↔ SequentiallyDiscreteSpace Y :=
  ⟨fun _ ↦ sequentiallyDiscreteSpace_of e, fun _ ↦ sequentiallyDiscreteSpace_of e.symm⟩

end Homeomorph

end FurtherProperties

end TopologyByExample
