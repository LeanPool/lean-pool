/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Separation.AlexandrovDiscrete
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance

/-!
# Alexandrov, almost discrete, hereditarily connected and anticompact spaces

This file introduces three small classes of spaces, uses Mathlib's fourth, and proves the
implications between them and the other properties of spaces that the project needs:

* a space is *Alexandrov* (Mathlib's `AlexandrovDiscrete`) if arbitrary intersections of open sets
  are open;
* a space is *almost discrete* (`TopologyByExample.AlmostDiscreteSpace`) if exactly one of its
  points is not isolated;
* a space is *hereditarily connected* (`TopologyByExample.HereditarilyConnectedSpace`) if every
  subset is preconnected; equivalently, its open sets form a chain under inclusion
  (`TopologyByExample.hereditarilyConnectedSpace_iff_isChain_isOpen`), or any two points are
  related by specialization one way or the other;
* a space is *anticompact* (`TopologyByExample.AnticompactSpace`) if its compact subsets are
  finite.

It also proves that a sequentially discrete space is totally path disconnected: a continuous map
from a first countable preconnected space to a sequentially discrete space is constant.

No separation axiom is assumed anywhere unless it is stated.

## Main statements

* `TopologyByExample.hereditarilyConnectedSpace_iff_isChain_isOpen`,
  `TopologyByExample.HereditarilyConnectedSpace.specializes_or_specializes`: the equivalent forms.
* `TopologyByExample.HereditarilyConnectedSpace.preirreducibleSpace`, `.ultraconnectedSpace`,
  `.completelyNormalSpace`, `.pathPreconnectedSpace`, `.locallyPathConnectedSpace`: a hereditarily
  connected space is hyperconnected, ultraconnected, completely normal, path connected and locally
  path connected.
* `TopologyByExample.AlmostDiscreteSpace.scatteredSpace`, `.completelyNormalSpace`, `.countable`:
  an almost discrete space is scattered and completely normal, and countable if it satisfies the
  countable chain condition.
* `TopologyByExample.isCompletelyMetrizableSpace_of_almostDiscreteSpace`: a first countable almost
  discrete T₁ space is completely metrizable, being a closed subspace of a countable product of
  discrete spaces.
* `TopologyByExample.extremallyDisconnected_of_almostDiscreteSpace_of_not_semiregularSpace`: an
  almost discrete space that is not semiregular is extremally disconnected.
* `TopologyByExample.hereditarilyConnectedSpace_of_preirreducibleSpace_of_completelyNormalSpace`: a
  completely normal hyperconnected space is hereditarily connected.
* `TopologyByExample.AnticompactSpace.totallyPathDisconnectedSpace`, `.finite`, `.countable`:
  an anticompact T₁ space is totally path disconnected; an anticompact compact space is finite; an
  anticompact σ-compact space is countable.
* `TopologyByExample.SequentiallyDiscreteSpace.totallyPathDisconnectedSpace`: a sequentially
  discrete space is totally path disconnected.
* `TopologyByExample.HereditarilyConnectedSpace.of_subsingleton`,
  `TopologyByExample.AnticompactSpace.of_finite`: a space with at most one point is hereditarily
  connected, and a finite space is anticompact (a finite space is Alexandrov by Mathlib's
  `Finite.toAlexandrovDiscrete`).
* `TopologyByExample.Homeomorph.alexandrovDiscrete_iff` and its relatives: the four properties are
  invariant under homeomorphism.

## Tags

Alexandrov topology, almost discrete, hereditarily connected, anticompact, sequentially discrete

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The classes -/

/-- A space is *almost discrete* if exactly one of its points is not isolated: some point `p` has
`{p}` not open, and every other singleton is open. A discrete space is not almost discrete. -/
@[MeasureTheory.unifIntegrable_iff_tendsto]
class AlmostDiscreteSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Some point is not isolated, and every other point is. -/
  exists_not_isOpen_singleton :
    ∃ p : X, ¬IsOpen ({p} : Set X) ∧ ∀ x, x ≠ p → IsOpen ({x} : Set X)

/-- A space is *hereditarily connected* if every subset of it is preconnected. -/
@[MeasureTheory.unifIntegrable_iff_tendsto]
class HereditarilyConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every subset is preconnected. -/
  isPreconnected : ∀ s : Set X, IsPreconnected s

/-- A space is *anticompact* if every compact subset of it is finite. -/
@[MeasureTheory.unifIntegrable_iff_tendsto]
class AnticompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every compact subset is finite. -/
  finite_of_isCompact : ∀ s : Set X, IsCompact s → s.Finite

/-! ### Spaces with at most one point, and finite spaces -/

/-- A space with at most one point is hereditarily connected: every subset has at most one
point. -/
instance (priority := 100) HereditarilyConnectedSpace.of_subsingleton [Subsingleton X] :
    HereditarilyConnectedSpace X :=
  ⟨fun s ↦ (subsingleton_of_subsingleton (s := s)).isPreconnected⟩

/-- A finite space is anticompact. -/
instance (priority := 100) AnticompactSpace.of_finite [Finite X] : AnticompactSpace X :=
  ⟨fun s _ ↦ s.toFinite⟩

/-! ### Hereditarily connected spaces -/

/-- A space is hereditarily connected if and only if its open sets form a chain under inclusion. -/
theorem hereditarilyConnectedSpace_iff_isChain_isOpen :
    HereditarilyConnectedSpace X ↔ IsChain (· ⊆ ·) {s : Set X | IsOpen s} := by
  refine ⟨fun h u hu v hv _ ↦ ?_, fun h ↦ ⟨fun s u v hu hv _ ⟨a, has, hau⟩ ⟨b, hbs, hbv⟩ ↦ ?_⟩⟩
  · by_contra huv
    simp only [not_or, not_subset] at huv
    obtain ⟨⟨x, hxu, hxv⟩, ⟨y, hyv, hyu⟩⟩ := huv
    obtain ⟨z, hz, hzu, hzv⟩ := h.isPreconnected {x, y} u v hu hv
      (insert_subset (Or.inl hxu) (singleton_subset_iff.2 (Or.inr hyv)))
      ⟨x, mem_insert x _, hxu⟩ ⟨y, mem_insert_of_mem x rfl, hyv⟩
    rcases hz with rfl | rfl
    exacts [hxv hzv, hyu hzu]
  · rcases h.total hu hv with huv | hvu
    exacts [⟨a, has, hau, huv hau⟩, ⟨b, hbs, hvu hbv, hbv⟩]

namespace HereditarilyConnectedSpace

variable [HereditarilyConnectedSpace X]

/-- In a hereditarily connected space the open sets form a chain under inclusion. -/
theorem isChain_isOpen : IsChain (· ⊆ ·) {s : Set X | IsOpen s} :=
  hereditarilyConnectedSpace_iff_isChain_isOpen.1 ‹_›

/-- Of two open sets of a hereditarily connected space, one contains the other. -/
theorem subset_or_subset {u v : Set X} (hu : IsOpen u) (hv : IsOpen v) : u ⊆ v ∨ v ⊆ u :=
  isChain_isOpen.total hu hv

/-- In a hereditarily connected space any two points are related by specialization, one way or the
other. -/
theorem specializes_or_specializes (x y : X) : x ⤳ y ∨ y ⤳ x := by
  by_contra h
  simp only [not_or, specializes_iff_forall_open, not_forall] at h
  obtain ⟨⟨u, hu, hyu, hxu⟩, ⟨v, hv, hxv, hyv⟩⟩ := h
  rcases subset_or_subset hu hv with huv | hvu
  exacts [hyv (huv hyu), hxu (hvu hxv)]

/-- Any two points of a hereditarily connected space lying in a set `F` are joined by a path in
`F`. -/
theorem joinedIn {F : Set X} {x y : X} (hx : x ∈ F) (hy : y ∈ F) : JoinedIn F x y := by
  rcases specializes_or_specializes x y with h | h
  exacts [h.joinedIn hx hy, (h.joinedIn hy hx).symm]

/-- A hereditarily connected space is hyperconnected: of two nonempty open sets, one contains the
other, so they meet. -/
instance (priority := 100) preirreducibleSpace : PreirreducibleSpace X :=
  ⟨fun u v hu hv ⟨a, _, hau⟩ ⟨b, _, hbv⟩ ↦ by
    rcases subset_or_subset hu hv with huv | hvu
    exacts [⟨a, trivial, hau, huv hau⟩, ⟨b, trivial, hvu hbv, hbv⟩]⟩

/-- A hereditarily connected space is ultraconnected: of two points, one lies in the closure of the
other. -/
instance (priority := 100) ultraconnectedSpace : UltraconnectedSpace X :=
  ⟨fun x y ↦ by
    rcases specializes_or_specializes x y with h | h
    · exact ⟨y, specializes_iff_mem_closure.1 h, subset_closure rfl⟩
    · exact ⟨x, subset_closure rfl, specializes_iff_mem_closure.1 h⟩⟩

/-- A hereditarily connected space is completely normal: of two separated sets one is empty, since
otherwise the complements of their closures would be open sets neither of which contains the
other. -/
instance (priority := 100) completelyNormalSpace : CompletelyNormalSpace X :=
  ⟨fun s t hst hts ↦ by
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    rcases t.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    exfalso
    rcases subset_or_subset (isClosed_closure (s := t)).isOpen_compl
      (isClosed_closure (s := s)).isOpen_compl with h | h
    · exact h (disjoint_left.1 hts ha) (subset_closure ha)
    · exact h (disjoint_right.1 hst hb) (subset_closure hb)⟩

/-- A hereditarily connected space is path connected: any two points are related by
specialization, and a specialization gives a path. -/
instance (priority := 100) pathPreconnectedSpace : PathPreconnectedSpace X :=
  ⟨fun _ _ ↦ (joinedIn (F := univ) (mem_univ _) (mem_univ _)).joined⟩

/-- A hereditarily connected space is locally path connected: any two points of an open set are
joined by a path inside it. -/
instance (priority := 100) locallyPathConnectedSpace : LocallyPathConnectedSpace X :=
  .of_bases (fun x ↦ (𝓝 x).basis_sets) fun x _ hU ↦
    ⟨x, mem_of_mem_nhds hU, fun _ hy ↦ joinedIn (mem_of_mem_nhds hU) hy⟩

end HereditarilyConnectedSpace

/-! ### Almost discrete spaces -/

open TopologicalSpace

/-- In a space in which every point other than `p` is isolated, every set not containing `p` is
open. -/
theorem isOpen_of_forall_ne_isOpen_singleton {p : X} (h : ∀ x, x ≠ p → IsOpen ({x} : Set X))
    {s : Set X} (hs : p ∉ s) : IsOpen s := by
  rw [← biUnion_of_singleton s]
  exact isOpen_biUnion fun x hx ↦ h x fun hxp ↦ hs (hxp ▸ hx)

/-- A space in which every point other than `p` is isolated is completely normal: of two separated
sets, one does not contain `p`, so is open, and the other lies in the complement of its
closure. -/
theorem completelyNormalSpace_of_forall_ne_isOpen_singleton (p : X)
    (h : ∀ x, x ≠ p → IsOpen ({x} : Set X)) : CompletelyNormalSpace X :=
  ⟨fun s t hst hts ↦ by
    by_cases hpt : p ∈ t
    · have hps : p ∉ s := fun hps ↦ disjoint_left.1 hts hps (subset_closure hpt)
      rw [(isOpen_of_forall_ne_isOpen_singleton h hps).nhdsSet_eq]
      exact disjoint_principal_nhdsSet.2 hst
    · rw [(isOpen_of_forall_ne_isOpen_singleton h hpt).nhdsSet_eq]
      exact disjoint_nhdsSet_principal.2 hts⟩

namespace AlmostDiscreteSpace

variable [AlmostDiscreteSpace X]

/-- An almost discrete space is scattered. -/
instance (priority := 100) scatteredSpace : ScatteredSpace X :=
  let ⟨p, _, h⟩ := exists_not_isOpen_singleton (X := X)
  scatteredSpace_of_forall_ne_isOpen_singleton p h

/-- An almost discrete space is completely normal. -/
instance (priority := 100) completelyNormalSpace : CompletelyNormalSpace X :=
  let ⟨p, _, h⟩ := exists_not_isOpen_singleton (X := X)
  completelyNormalSpace_of_forall_ne_isOpen_singleton p h

/-- An almost discrete space satisfying the countable chain condition is countable: the isolated
points form a family of pairwise disjoint nonempty open sets. -/
theorem countable
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) : Countable X := by
  obtain ⟨p, -, h⟩ := exists_not_isOpen_singleton (X := X)
  have hS := hccc ((fun x ↦ ({x} : Set X)) '' {p}ᶜ)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨h x hx, singleton_nonempty x⟩)
    (by
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hxy
      exact disjoint_singleton.2 fun h ↦ hxy (h ▸ rfl))
  rw [← countable_univ_iff, ← compl_union_self {p}]
  exact (countable_of_injective_of_countable_image singleton_injective.injOn hS).union
    (countable_singleton p)

/-- An almost discrete space is nonempty. -/
theorem nonempty : Nonempty X :=
  let ⟨p, _⟩ := exists_not_isOpen_singleton (X := X)
  ⟨p⟩

/-- An almost discrete space has at least two points: in a space with one point, that point is
isolated. -/
theorem nontrivial : Nontrivial X := by
  obtain ⟨p, hp, -⟩ := exists_not_isOpen_singleton (X := X)
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hp (by rw [Subsingleton.eq_univ_of_nonempty (singleton_nonempty p)]; exact isOpen_univ)

/-- An almost discrete space is not discrete. -/
theorem not_discreteTopology : ¬DiscreteTopology X := fun _ ↦
  let ⟨_, hp, _⟩ := exists_not_isOpen_singleton (X := X)
  hp (isOpen_discrete _)

end AlmostDiscreteSpace

/-- `nonempty_of_literal h` proves `Nonempty X` from a hypothesis `h` that `X` is almost discrete,
or that `X` lacks a property every space with at most one point has (see `subsingleton_space`). -/
macro (name := nonemptyOfLiteral) "nonempty_of_literal " h:term : tactic =>
  `(tactic| first
    | (have := $h; exact TopologyByExample.AlmostDiscreteSpace.nonempty)
    | exact by_contra fun hc ↦ $h (by rw [not_nonempty_iff] at hc; subsingleton_space))

/-- `nontrivial_of_literal h` proves `Nontrivial X` from a hypothesis `h` that `X` is almost
discrete, or that `X` lacks a property every space with at most one point has (see
`subsingleton_space`). -/
macro (name := nontrivialOfLiteral) "nontrivial_of_literal " h:term : tactic =>
  `(tactic| first
    | (have := $h; exact TopologyByExample.AlmostDiscreteSpace.nontrivial)
    | refine by_contra fun hc ↦ $h ?_
      rw [not_nontrivial_iff_subsingleton] at hc
      subsingleton_space)

/-! ### Sequentially discrete spaces -/

namespace SequentiallyDiscreteSpace

/-- A continuous map from a first countable space to a sequentially discrete space is locally
constant: a sequence converging to a point is sent to a sequence converging to its image, which is
eventually equal to it. -/
theorem isLocallyConstant [FirstCountableTopology Y] [SequentiallyDiscreteSpace X] {f : Y → X}
    (hf : Continuous f) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq f).2 fun y ↦ eventually_iff_seq_eventually.2 fun u hu ↦
    eventually_eq_of_tendsto (f ∘ u) (f y) ((hf.tendsto y).comp hu)

/-- A sequentially discrete space is totally path disconnected: a path is locally constant, and the
unit interval is connected. -/
instance (priority := 100) totallyPathDisconnectedSpace [SequentiallyDiscreteSpace X] :
    TotallyPathDisconnectedSpace X :=
  ⟨fun x y hxy ↦ by
    let γ := hxy.somePath
    simpa using (isLocallyConstant γ.continuous).apply_eq_of_preconnectedSpace 0 1⟩

end SequentiallyDiscreteSpace

/-! ### Anticompact spaces -/

namespace AnticompactSpace

variable [AnticompactSpace X]

/-- An anticompact T₁ space is sequentially discrete: a convergent sequence together with its limit
is compact, so finite, and the finitely many values other than the limit form a closed set missing
it. -/
theorem sequentiallyDiscreteSpace [T1Space X] : SequentiallyDiscreteSpace X :=
  ⟨fun u x hu ↦ by
    have hfin : (range u \ {x}).Finite :=
      ((finite_of_isCompact _ hu.isCompact_insert_range).subset
        (subset_insert x (range u))).sdiff
    filter_upwards [hu (hfin.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)] with n hn
    by_contra hne
    exact hn ⟨mem_range_self n, hne⟩⟩

/-- An anticompact T₁ space is totally path disconnected. -/
instance (priority := 100) totallyPathDisconnectedSpace [T1Space X] :
    TotallyPathDisconnectedSpace X :=
  have := sequentiallyDiscreteSpace (X := X)
  inferInstance

/-- An anticompact compact space is finite. -/
theorem finite [CompactSpace X] : Finite X :=
  finite_univ_iff.1 (finite_of_isCompact univ isCompact_univ)

/-- An anticompact σ-compact space is countable: it is a countable union of compact, hence finite,
sets. -/
theorem countable [SigmaCompactSpace X] : Countable X := by
  rw [← countable_univ_iff, ← iUnion_compactCovering]
  exact countable_iUnion fun n ↦ (finite_of_isCompact _ (isCompact_compactCovering X n)).countable

end AnticompactSpace

/-! ### Invariance under homeomorphism -/

namespace Homeomorph

/-- Being Alexandrov is invariant under homeomorphism. -/
theorem alexandrovDiscrete_iff (e : X ≃ₜ Y) : AlexandrovDiscrete X ↔ AlexandrovDiscrete Y :=
  ⟨fun _ ↦ e.symm.isInducing.alexandrovDiscrete, fun _ ↦ e.isInducing.alexandrovDiscrete⟩

private theorem almostDiscreteSpace_of (e : X ≃ₜ Y) [AlmostDiscreteSpace X] :
    AlmostDiscreteSpace Y := by
  obtain ⟨p, hp, h⟩ := AlmostDiscreteSpace.exists_not_isOpen_singleton (X := X)
  refine ⟨⟨e p, fun hep ↦ hp ?_, fun y hy ↦ ?_⟩⟩
  · rwa [← e.isOpen_image, image_singleton]
  · have := h (e.symm y) fun h ↦ hy (by rw [← h, e.apply_symm_apply])
    rwa [← e.isOpen_image, image_singleton, e.apply_symm_apply] at this

/-- Being almost discrete is invariant under homeomorphism. -/
theorem almostDiscreteSpace_iff (e : X ≃ₜ Y) : AlmostDiscreteSpace X ↔ AlmostDiscreteSpace Y :=
  ⟨fun _ ↦ almostDiscreteSpace_of e, fun _ ↦ almostDiscreteSpace_of e.symm⟩

private theorem hereditarilyConnectedSpace_of (e : X ≃ₜ Y) [HereditarilyConnectedSpace X] :
    HereditarilyConnectedSpace Y :=
  ⟨fun s ↦ e.image_preimage s ▸
    (HereditarilyConnectedSpace.isPreconnected _).image e e.continuous.continuousOn⟩

/-- Being hereditarily connected is invariant under homeomorphism. -/
theorem hereditarilyConnectedSpace_iff (e : X ≃ₜ Y) :
    HereditarilyConnectedSpace X ↔ HereditarilyConnectedSpace Y :=
  ⟨fun _ ↦ hereditarilyConnectedSpace_of e, fun _ ↦ hereditarilyConnectedSpace_of e.symm⟩

private theorem anticompactSpace_of (e : X ≃ₜ Y) [AnticompactSpace X] : AnticompactSpace Y :=
  ⟨fun _ hs ↦ (AnticompactSpace.finite_of_isCompact _ (e.isCompact_preimage.2 hs)).of_preimage
    e.surjective⟩

/-- Being anticompact is invariant under homeomorphism. -/
theorem anticompactSpace_iff (e : X ≃ₜ Y) : AnticompactSpace X ↔ AnticompactSpace Y :=
  ⟨fun _ ↦ anticompactSpace_of e, fun _ ↦ anticompactSpace_of e.symm⟩

end Homeomorph

/-! ### Almost discrete spaces -/

/-- A first countable almost discrete T₁ space is completely metrizable: it is a closed subspace
of a countable product of discrete spaces. -/
theorem isCompletelyMetrizableSpace_of_almostDiscreteSpace [T1Space X] [FirstCountableTopology X]
    [AlmostDiscreteSpace X] : IsCompletelyMetrizableSpace X := by
  classical
  obtain ⟨p, -, hiso⟩ := AlmostDiscreteSpace.exists_not_isOpen_singleton (X := X)
  obtain ⟨V, hV⟩ := (𝓝 p).exists_antitone_basis
  have hpV : ∀ k, p ∈ V k := fun k ↦ mem_of_mem_nhds (hV.mem k)
  -- Every point other than `p` lies outside some `V k`.
  have hout : ∀ y, y ≠ p → ∃ k, y ∉ V k := fun y hy ↦ by
    obtain ⟨k, -, hk⟩ := hV.toHasBasis.mem_iff.1 (isOpen_compl_singleton.mem_nhds hy.symm)
    exact ⟨k, fun hyk ↦ hk hyk rfl⟩
  let _ : TopologicalSpace (Option X) := ⊥
  have : DiscreteTopology (Option X) := ⟨rfl⟩
  let g : X → ℕ → Option X := fun y k ↦ if y ∈ V k then none else some y
  have hgp : g p = fun _ ↦ none := funext fun k ↦ by simp [g, hpV k]
  have hg_some : ∀ y z k, g y k = some z → y = z ∧ y ∉ V k := fun y z k h ↦ by
    by_cases hy : y ∈ V k
    · simp [g, hy] at h
    · simp only [g, hy] at h
      exact ⟨Option.some_injective _ h, hy⟩
  have hg_none : ∀ y k, g y k = none ↔ y ∈ V k := fun y k ↦ by
    by_cases hy : y ∈ V k <;> simp [g, hy]
  have hcont : Continuous g := by
    refine continuous_pi fun k ↦ continuous_iff_continuousAt.2 fun y ↦ ?_
    by_cases hy : y = p
    · rw [hy]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hV.mem k] with z hz
      rw [(hg_none p k).2 (hpV k), (hg_none z k).2 hz]
    · rw [ContinuousAt, (isOpen_singleton_iff_nhds_eq_pure y).1 (hiso y hy)]
      exact tendsto_pure_nhds _ _
  have hinj : Function.Injective g := by
    have key : ∀ y z, y ≠ p → g y = g z → y = z := fun y z hy h ↦ by
      obtain ⟨k, hk⟩ := hout y hy
      have hyk : g y k = some y := by simp [g, hk]
      exact ((hg_some z y k (h ▸ hyk)).1).symm
    intro y z h
    by_cases hy : y = p
    · by_cases hz : z = p
      · rw [hy, hz]
      · exact (key z y hz h.symm).symm
    · exact key y z hy h
  have hclosed : IsClosedMap g := by
    intro C hC
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun w hw ↦ ?_)
    by_cases hw' : ∃ k y, w k = some y
    · obtain ⟨k, y, hk⟩ := hw'
      have h₀ : ({some y} : Set (Option X)) ∈ 𝓝 (w k) :=
        hk ▸ (isOpen_discrete {some y}).mem_nhds rfl
      have h₁ : {w' : ℕ → Option X | w' k = some y} ∈ 𝓝 w :=
        (continuous_apply k).continuousAt.preimage_mem_nhds h₀
      by_cases hyC : y ∈ C
      · have h₂ : w ≠ g y := fun hwy ↦ hw ⟨y, hyC, hwy.symm⟩
        filter_upwards [h₁, isOpen_compl_singleton.mem_nhds h₂] with w' hw'k hw'y
        rintro ⟨c, -, rfl⟩
        obtain ⟨rfl, -⟩ := hg_some c y k hw'k
        exact hw'y rfl
      · filter_upwards [h₁] with w' hw'k
        rintro ⟨c, hc, rfl⟩
        obtain ⟨rfl, -⟩ := hg_some c y k hw'k
        exact hyC hc
    · push Not at hw'
      have hwp : w = g p := by
        rw [hgp]
        funext k
        exact Option.eq_none_iff_forall_ne_some.2 (hw' k)
      have hpC : p ∉ C := fun hp ↦ hw ⟨p, hp, hwp.symm⟩
      obtain ⟨k, -, hk⟩ := hV.toHasBasis.mem_iff.1 (hC.isOpen_compl.mem_nhds hpC)
      have h₀ : ({none} : Set (Option X)) ∈ 𝓝 (w k) := by
        rw [hwp, hgp]
        exact (isOpen_discrete {none}).mem_nhds rfl
      have h₁ : {w' : ℕ → Option X | w' k = none} ∈ 𝓝 w :=
        (continuous_apply k).continuousAt.preimage_mem_nhds h₀
      filter_upwards [h₁] with w' hw'k
      rintro ⟨c, hc, rfl⟩
      exact hk ((hg_none c k).1 hw'k) hc
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj
    hclosed).IsCompletelyMetrizableSpace

/-- An almost discrete space that is not semiregular is extremally disconnected. No separation
axiom is assumed; a T₁ almost discrete space is always semiregular. -/
theorem extremallyDisconnected_of_almostDiscreteSpace_of_not_semiregularSpace
    [AlmostDiscreteSpace X] (h : ¬SemiregularSpace X) : ExtremallyDisconnected X := by
  obtain ⟨p, -, hiso⟩ := AlmostDiscreteSpace.exists_not_isOpen_singleton (X := X)
  -- A set is open as soon as it is a neighbourhood of `p` when it contains `p`.
  have hopen : ∀ s : Set X, (p ∈ s → s ∈ 𝓝 p) → IsOpen s := fun s hs ↦
    isOpen_iff_mem_nhds.2 fun y hy ↦ by
      by_cases hyp : y = p
      · rw [hyp] at hy ⊢
        exact hs hy
      · exact mem_of_superset ((hiso y hyp).mem_nhds rfl) (singleton_subset_iff.2 hy)
  -- Taking the closure of a set adds at most the point `p`.
  have hcl : ∀ s : Set X, closure s ⊆ insert p s := fun s y hy ↦ by
    by_cases hyp : y = p
    · exact .inl hyp
    · obtain ⟨z, hzy, hzs⟩ := mem_closure_iff.1 hy {y} (hiso y hyp) rfl
      rw [mem_singleton_iff.1 hzy] at hzs
      exact .inr hzs
  refine ⟨fun U hU ↦ ?_⟩
  by_contra hcU
  refine h ⟨isTopologicalBasis_of_isOpen_of_nhds (fun s hs ↦ ?_) fun a u hau hu ↦ ?_⟩
  · rw [← show interior (closure s) = s from hs]
    exact isOpen_interior
  by_cases hap : a = p
  · -- An open set containing `p` is closed, hence regular open.
    refine ⟨u, ?_, hau, subset_rfl⟩
    have hclu : closure u = u :=
      (subset_antisymm (fun y hy ↦ (hcl u hy).elim (fun hyp ↦ hyp ▸ hap ▸ hau) id)
        subset_closure)
    change interior (closure u) = u
    rw [hclu, hu.interior_eq]
  · -- The singleton of an isolated point is regular open, or else `closure U` would be open.
    refine ⟨{a}, ?_, rfl, singleton_subset_iff.2 hau⟩
    change interior (closure {a}) = {a}
    refine subset_antisymm (fun y hy ↦ ?_) (interior_maximal subset_closure (hiso a hap))
    rcases hcl {a} (interior_subset hy) with hyp | hya
    · exfalso
      refine hcU (hopen _ fun hpU ↦ ?_)
      have hW : interior (closure {a}) ∈ 𝓝 p := isOpen_interior.mem_nhds (hyp ▸ hy)
      obtain ⟨z, hzW, hzU⟩ := mem_closure_iff_nhds.1 hpU _ hW
      rcases hcl {a} (interior_subset hzW) with hzp | hza
      · exact mem_of_superset (hU.mem_nhds (hzp ▸ hzU)) subset_closure
      · refine mem_of_superset hW fun w hw ↦ ?_
        rcases hcl {a} (interior_subset hw) with hwp | hwa
        · exact hwp ▸ hpU
        · rw [mem_singleton_iff.1 hwa, ← mem_singleton_iff.1 hza]
          exact subset_closure hzU
    · exact hya

/-! ### Hyperconnected spaces -/

/-- A completely normal hyperconnected space is hereditarily connected: two separated nonempty
sets would have disjoint nonempty open neighbourhoods. -/
theorem hereditarilyConnectedSpace_of_preirreducibleSpace_of_completelyNormalSpace
    [PreirreducibleSpace X] [CompletelyNormalSpace X] : HereditarilyConnectedSpace X := by
  refine ⟨fun s u v hu hv _ hsu hsv ↦ ?_⟩
  by_contra hne
  have h₁ : Disjoint (closure (s ∩ u)) (s ∩ v) := by
    refine Set.disjoint_left.2 fun y hyc ⟨_, hyv⟩ ↦ ?_
    obtain ⟨z, hzv, hzs, hzu⟩ := mem_closure_iff.1 hyc v hv hyv
    exact hne ⟨z, hzs, hzu, hzv⟩
  have h₂ : Disjoint (s ∩ u) (closure (s ∩ v)) := by
    refine Set.disjoint_right.2 fun y hyc ⟨_, hyu⟩ ↦ ?_
    obtain ⟨z, hzu, hzs, hzv⟩ := mem_closure_iff.1 hyc u hu hyu
    exact hne ⟨z, hzs, hzu, hzv⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    separatedNhds_iff_disjoint.2 (CompletelyNormalSpace.completely_normal h₁ h₂)
  obtain ⟨y, hy⟩ := hsu
  obtain ⟨z, hz⟩ := hsv
  obtain ⟨w, -, hwU, hwV⟩ := PreirreducibleSpace.isPreirreducible_univ U V hU hV
    ⟨y, trivial, hAU hy⟩ ⟨z, trivial, hBV hz⟩
  exact Set.disjoint_left.1 hUV hwU hwV

end TopologyByExample
