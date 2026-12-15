/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Connected.PathConnected
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
import LeanPool.TopologyByExample.Theorems.Connectedness
import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
import LeanPool.TopologyByExample.Theorems.Disconnectedness
import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.Separation

/-!
# Extending a space by an upward-closed tail `ℕ`

Given any topological space `B`, `TopologyByExample.OpenNatExtension B` equips the disjoint union
`B ⊕ ℕ` with the topology in which `U` is open if and only if:

* `Sum.inl ⁻¹' U` is open in `B`,
* `Sum.inr ⁻¹' U` is downward closed in `ℕ` (`m ≤ n → inr n ∈ U → inr m ∈ U`), and
* whenever `U` meets `range Sum.inr`, it contains all of `range Sum.inl`.

Equivalently, the open sets are the open subsets of `B`, the sets `B ⊔ {k | k ≤ n}` (`n : ℕ`), and
the whole space.

This functor turns `B` into a non-T₁, ultraconnected (hence normal, strongly connected, and path
connected), non-biconnected, non-countably-metacompact space while preserving and reflecting `T₀`,
complete normality, local connectedness, local path connectedness, and scatteredness, preserving
arc connectedness (for nontrivial `B`), reflecting local arc connectedness, and refuting arc
connectedness whenever `B` admits a continuous map with countable fibres into a totally
path-disconnected space.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace unitInterval
open scoped Cardinal

universe u

namespace TopologyByExample

/-- Extending a topological space `B` by an open embedding into `B ⊕ ℕ` with a downward-closed
open tail on `ℕ`. -/
def OpenNatExtension (B : Type u) : Type u := B ⊕ ℕ

namespace OpenNatExtension

variable {B : Type u}

/-- Inclusion of `B` into `OpenNatExtension B`. -/
def inl (b : B) : OpenNatExtension B := Sum.inl b

/-- Inclusion of `ℕ` into `OpenNatExtension B`. -/
def inr (n : ℕ) : OpenNatExtension B := Sum.inr n

/-- `inl` is injective. -/
theorem inl_injective : Function.Injective (inl : B → OpenNatExtension B) := Sum.inl_injective

/-- `inr` is injective. -/
theorem inr_injective : Function.Injective (inr : ℕ → OpenNatExtension B) := Sum.inr_injective

/-- Images of `inl` and `inr` are disjoint. -/
theorem inl_ne_inr (b : B) (n : ℕ) : inl b ≠ inr n := Sum.inl_ne_inr

/-- `OpenNatExtension B` is always nonempty. -/
instance nonempty : Nonempty (OpenNatExtension B) := ⟨inr 0⟩

/-- `OpenNatExtension B` is always nontrivial. -/
instance nontrivial : Nontrivial (OpenNatExtension B) :=
  ⟨⟨inr 0, inr 1, fun h ↦ by cases inr_injective h⟩⟩

variable [TopologicalSpace B]

/-- Open-set predicate defining the topology on `OpenNatExtension B`. -/
def IsOpenSet (U : Set (OpenNatExtension B)) : Prop :=
  IsOpen (inl ⁻¹' U) ∧
  (∀ n m : ℕ, m ≤ n → inr n ∈ U → inr m ∈ U) ∧
  ((∃ n : ℕ, inr n ∈ U) → ∀ b : B, inl b ∈ U)

instance instTopologicalSpace : TopologicalSpace (OpenNatExtension B) where
  IsOpen := IsOpenSet
  isOpen_univ := ⟨isOpen_univ, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  isOpen_inter U V hU hV :=
    ⟨hU.1.inter hV.1,
      fun n m hmn ⟨hnU, hnV⟩ ↦ ⟨hU.2.1 n m hmn hnU, hV.2.1 n m hmn hnV⟩,
      fun ⟨n, hnU, hnV⟩ b ↦ ⟨hU.2.2 ⟨n, hnU⟩ b, hV.2.2 ⟨n, hnV⟩ b⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun n m hmn hn ↦ ?_, fun ⟨n, hn⟩ b ↦ ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · obtain ⟨U, hU, hnU⟩ := mem_sUnion.1 hn
      exact mem_sUnion.2 ⟨U, hU, (hS U hU).2.1 n m hmn hnU⟩
    · obtain ⟨U, hU, hnU⟩ := mem_sUnion.1 hn
      exact mem_sUnion.2 ⟨U, hU, (hS U hU).2.2 ⟨n, hnU⟩ b⟩

/-- Characterisation of open sets in `OpenNatExtension B`. -/
theorem isOpen_iff {U : Set (OpenNatExtension B)} : IsOpen U ↔ IsOpenSet U := Iff.rfl

/-- Canonical basic open set `B ⊔ {k | k ≤ n}` in `OpenNatExtension B`. -/
def upTo (n : ℕ) : Set (OpenNatExtension B) :=
  { z | match z with
    | Sum.inl _ => True
    | Sum.inr k => k ≤ n }

/-- Every basic set `upTo n` is open. -/
theorem isOpen_upTo (n : ℕ) : IsOpen (upTo (B := B) n) :=
  ⟨isOpen_univ, fun _ _ hmk hkn ↦ hmk.trans hkn, fun _ _ ↦ trivial⟩

/-- `inl : B → OpenNatExtension B` is continuous. -/
theorem continuous_inl : Continuous (inl : B → OpenNatExtension B) :=
  continuous_def.2 fun _ hU ↦ hU.1

/-- `inl : B → OpenNatExtension B` is an open embedding. -/
theorem isOpenEmbedding_inl : IsOpenEmbedding (inl : B → OpenNatExtension B) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_inl inl_injective
    fun U hU ↦ ?_
  refine ⟨?_, fun n _ _ hn ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · rwa [preimage_image_eq U inl_injective]
  · obtain ⟨b, _, hbn⟩ := hn
    exact (inl_ne_inr b n hbn).elim
  · obtain ⟨b, _, hbn⟩ := hn
    exact (inl_ne_inr b n hbn).elim

/-- Every `inr n` is in the closure of `{inl b}`. -/
theorem specializes_inl_inr (b : B) (n : ℕ) :
    (inl b : OpenNatExtension B) ⤳ inr n := by
  rw [specializes_iff_forall_open]
  intro U hU hn
  exact hU.2.2 ⟨n, hn⟩ b

/-- If `m ≤ n`, then `inr n` is in the closure of `{inr m}`. -/
theorem specializes_inr_inr {m n : ℕ} (hmn : m ≤ n) :
    (inr m : OpenNatExtension B) ⤳ inr n := by
  rw [specializes_iff_forall_open]
  intro U hU hn
  exact hU.2.1 n m hmn hn

/-- `OpenNatExtension B` is `T₀` if and only if `B` is `T₀`. -/
theorem t0Space_iff : T0Space (OpenNatExtension B) ↔ T0Space B := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.isEmbedding.t0Space, fun _ ↦ ⟨fun z₁ z₂ hin ↦ ?_⟩⟩
  rcases z₁ with b₁ | m <;> rcases z₂ with b₂ | n
  · have hb : Inseparable b₁ b₂ :=
      (isOpenEmbedding_inl.isEmbedding.isInducing.inseparable_iff).1 hin
    exact congrArg inl hb.eq
  · exfalso
    have hmem : inr n ∈ range (inl : B → OpenNatExtension B) :=
      (hin.mem_open_iff isOpenEmbedding_inl.isOpen_range).1 ⟨b₁, rfl⟩
    obtain ⟨b, hb⟩ := hmem
    exact inl_ne_inr b n hb
  · exfalso
    have hmem : inr m ∈ range (inl : B → OpenNatExtension B) :=
      (hin.mem_open_iff isOpenEmbedding_inl.isOpen_range).2 ⟨b₂, rfl⟩
    obtain ⟨b, hb⟩ := hmem
    exact inl_ne_inr b m hb
  · have h1 : n ≤ m :=
      (inseparable_iff_forall_isOpen.1 hin (upTo m) (isOpen_upTo m)).1 (le_rfl : m ≤ m)
    have h2 : m ≤ n :=
      (inseparable_iff_forall_isOpen.1 hin (upTo n) (isOpen_upTo n)).2 (le_rfl : n ≤ n)
    exact congrArg inr (le_antisymm h2 h1)

/-- `OpenNatExtension B` is `T₀` whenever `B` is `T₀`. -/
instance t0Space [T0Space B] : T0Space (OpenNatExtension B) :=
  t0Space_iff.2 inferInstance

/-- If `B` is not `T₀`, then `OpenNatExtension B` is not `T₀`. -/
theorem not_t0Space_of_not (h : ¬T0Space B) : ¬T0Space (OpenNatExtension B) :=
  fun h' ↦ h (t0Space_iff.1 h')

/-- `OpenNatExtension B` is never `T₁`. -/
theorem not_t1Space : ¬T1Space (OpenNatExtension B) := fun _ ↦ by
  have heq : (inr 0 : OpenNatExtension B) = inr 1 :=
    (specializes_inr_inr (B := B) (Nat.zero_le 1)).eq
  cases inr_injective heq

/-- `OpenNatExtension B` is always ultraconnected (hence normal, strongly connected, and
path connected). -/
instance ultraconnectedSpace : UltraconnectedSpace (OpenNatExtension B) := by
  rw [ultraconnectedSpace_iff_exists_specializes]
  intro z₁ z₂
  rcases z₁ with b₁ | m <;> rcases z₂ with b₂ | n
  · exact ⟨inr 0, specializes_inl_inr b₁ 0, specializes_inl_inr b₂ 0⟩
  · exact ⟨inr n, specializes_inl_inr b₁ n, specializes_rfl⟩
  · exact ⟨inr m, specializes_rfl, specializes_inl_inr b₂ m⟩
  · exact ⟨inr (max m n), specializes_inr_inr (le_max_left _ _),
      specializes_inr_inr (le_max_right _ _)⟩

/-- `OpenNatExtension B` is always connected. -/
instance connectedSpace : ConnectedSpace (OpenNatExtension B) where
  isPreconnected_univ :=
    (inferInstance : PreconnectedSpace (OpenNatExtension B)).isPreconnected_univ
  toNonempty := inferInstance

/-- `OpenNatExtension B` is always path connected. -/
instance pathConnectedSpace : PathConnectedSpace (OpenNatExtension B) :=
  PathPreconnectedSpace.pathConnectedSpace

/-- `OpenNatExtension B` is completely normal if and only if `B` is completely normal. -/
theorem completelyNormalSpace_iff :
    CompletelyNormalSpace (OpenNatExtension B) ↔ CompletelyNormalSpace B := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.isInducing.completelyNormalSpace,
    fun _ ↦ ⟨fun A C hAC hCA ↦ separatedNhds_iff_disjoint.1 ?_⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, haA⟩
  · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, empty_disjoint univ⟩
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hcC⟩
  · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, disjoint_empty univ⟩
  have hno_inr : ∀ {S T : Set (OpenNatExtension B)}, Disjoint (closure S) T →
      Disjoint S (closure T) → S.Nonempty → ∀ n : ℕ, inr n ∉ T := by
    intro S T hST hTS ⟨s, hsS⟩ n hnT
    rcases s with b | m
    · exact disjoint_left.1 hST
        (closure_mono (singleton_subset_iff.2 hsS) (specializes_inl_inr b n).mem_closure) hnT
    · rcases le_total m n with hmn | hnm
      · exact disjoint_left.1 hST
          (closure_mono (singleton_subset_iff.2 hsS) (specializes_inr_inr hmn).mem_closure) hnT
      · exact disjoint_left.1 hTS hsS
          (closure_mono (singleton_subset_iff.2 hnT) (specializes_inr_inr hnm).mem_closure)
  have hA_sub : A ⊆ range inl := fun z hz ↦ by
    rcases z with b | n
    · exact ⟨b, rfl⟩
    · exact (hno_inr hCA.symm hAC.symm ⟨c, hcC⟩ n hz).elim
  have hC_sub : C ⊆ range inl := fun z hz ↦ by
    rcases z with b | n
    · exact ⟨b, rfl⟩
    · exact (hno_inr hAC hCA ⟨a, haA⟩ n hz).elim
  have h1 : Disjoint (closure (inl ⁻¹' A)) (inl ⁻¹' C) :=
    (hAC.preimage inl).mono_left (continuous_inl.closure_preimage_subset A)
  have h2 : Disjoint (inl ⁻¹' A) (closure (inl ⁻¹' C)) :=
    (hCA.preimage inl).mono_right (continuous_inl.closure_preimage_subset C)
  obtain ⟨U, V, hU, hV, hAU, hCV, hUV⟩ := separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
  refine ⟨inl '' U, inl '' V,
    isOpenEmbedding_inl.isOpenMap U hU, isOpenEmbedding_inl.isOpenMap V hV,
    fun z hz ↦ ?_, fun z hz ↦ ?_, disjoint_image_of_injective inl_injective hUV⟩
  · obtain ⟨b, rfl⟩ := hA_sub hz
    exact ⟨b, hAU hz, rfl⟩
  · obtain ⟨b, rfl⟩ := hC_sub hz
    exact ⟨b, hCV hz, rfl⟩

/-- `OpenNatExtension B` is completely normal whenever `B` is. -/
instance completelyNormalSpace [CompletelyNormalSpace B] :
    CompletelyNormalSpace (OpenNatExtension B) :=
  completelyNormalSpace_iff.2 inferInstance

/-- `OpenNatExtension B` is never countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace (OpenNatExtension B) := by
  classical
  intro hCM
  let U : Set (Set (OpenNatExtension B)) := range (upTo : ℕ → Set (OpenNatExtension B))
  have hUc : U.Countable := countable_range _
  have hUo : ∀ u ∈ U, IsOpen u := by
    rintro _ ⟨n, rfl⟩
    exact isOpen_upTo n
  have hUcov : ⋃₀ U = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    rcases z with b | n
    · exact mem_sUnion.2 ⟨upTo 0, ⟨0, rfl⟩, trivial⟩
    · exact mem_sUnion.2 ⟨upTo n, ⟨n, rfl⟩, (le_rfl : n ≤ n)⟩
  obtain ⟨V, hVo, hVcov, hVpf, hVref⟩ := hCM.pointFinite_refinement U hUc hUo hUcov
  have hbound : ∀ v : V, ∃ n : ℕ, (v : Set (OpenNatExtension B)) ⊆ upTo n := fun v ↦ by
    obtain ⟨_, ⟨n, rfl⟩, hvn⟩ := hVref v v.property
    exact ⟨n, hvn⟩
  choose nOf hnOf using hbound
  let F : Set V := { v : V | inr 0 ∈ (v : Set (OpenNatExtension B)) }
  have hF_fin : F.Finite := hVpf (inr 0)
  let M : ℕ := hF_fin.toFinset.sup nOf + 1
  obtain ⟨v₀, hv₀, hmemM⟩ := mem_sUnion.1 (hVcov ▸ mem_univ (inr M) : inr M ∈ ⋃₀ V)
  have hmem0 : inr 0 ∈ v₀ := (hVo v₀ hv₀).2.1 M 0 (Nat.zero_le M) hmemM
  have hv₀F : (⟨v₀, hv₀⟩ : V) ∈ hF_fin.toFinset := hF_fin.mem_toFinset.2 hmem0
  have hle : nOf ⟨v₀, hv₀⟩ ≤ hF_fin.toFinset.sup nOf := Finset.le_sup hv₀F
  have hM : M ≤ nOf ⟨v₀, hv₀⟩ := hnOf ⟨v₀, hv₀⟩ hmemM
  omega

/-- `OpenNatExtension B` is never biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace (OpenNatExtension B) := fun _ ↦ by
  let S₁ : Set (OpenNatExtension B) := {inr 0, inr 1}
  let S₂ : Set (OpenNatExtension B) := {inr 2, inr 3}
  have hpc₁ : IsPathConnected S₁ :=
    isPathConnected_iff.2 ⟨⟨inr 0, Or.inl rfl⟩, fun a ha b hb ↦ by
      have h0 : ∀ z ∈ S₁, JoinedIn S₁ (inr 0) z := fun z hz ↦ by
        rcases hz with rfl | rfl
        · exact JoinedIn.refl (Or.inl rfl)
        · exact (specializes_inr_inr (Nat.zero_le 1)).joinedIn (Or.inl rfl) (Or.inr rfl)
      exact (h0 a ha).symm.trans (h0 b hb)⟩
  have hpc₂ : IsPathConnected S₂ :=
    isPathConnected_iff.2 ⟨⟨inr 2, Or.inl rfl⟩, fun a ha b hb ↦ by
      have h2 : ∀ z ∈ S₂, JoinedIn S₂ (inr 2) z := fun z hz ↦ by
        rcases hz with rfl | rfl
        · exact JoinedIn.refl (Or.inl rfl)
        · exact (specializes_inr_inr (by decide : 2 ≤ 3)).joinedIn (Or.inl rfl) (Or.inr rfl)
      exact (h2 a ha).symm.trans (h2 b hb)⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    rintro _ (rfl | rfl) (h | h) <;> cases inr_injective h
  have hnt₁ : S₁.Nontrivial :=
    ⟨inr 0, Or.inl rfl, inr 1, Or.inr rfl, fun h ↦ by cases inr_injective h⟩
  have hnt₂ : S₂.Nontrivial :=
    ⟨inr 2, Or.inl rfl, inr 3, Or.inr rfl, fun h ↦ by cases inr_injective h⟩
  rcases BiconnectedSpace.subsingleton_or_subsingleton
      hpc₁.isConnected.isPreconnected hpc₂.isConnected.isPreconnected hdisj with hs | hs
  · exact hnt₁.not_subsingleton hs
  · exact hnt₂.not_subsingleton hs

/-- Every basic open set `upTo n` is path connected. -/
theorem isPathConnected_upTo (n : ℕ) : IsPathConnected (upTo (B := B) n) := by
  refine ⟨inr n, (le_rfl : n ≤ n), fun z hz ↦ ?_⟩
  rcases z with b | k
  · exact ((specializes_inl_inr b n).joinedIn (F := upTo n) trivial (le_rfl : n ≤ n)).symm
  · exact ((specializes_inr_inr hz).joinedIn (F := upTo n) hz (le_rfl : n ≤ n)).symm

/-- `OpenNatExtension B` is locally connected if and only if `B` is locally connected. -/
theorem locallyConnectedSpace_iff :
    LocallyConnectedSpace (OpenNatExtension B) ↔ LocallyConnectedSpace B := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.locallyConnectedSpace, fun _ ↦ ?_⟩
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro z S hS
  obtain ⟨W, hWS, hW, hzW⟩ := mem_nhds_iff.1 hS
  rcases z with b | n
  · obtain ⟨V, hVnhds, hVconn, hVW⟩ :=
      locallyConnectedSpace_iff_connected_subsets.1 ‹_› b (inl ⁻¹' W) (hW.1.mem_nhds hzW)
    refine ⟨inl '' V, ?_, hVconn.image inl continuous_inl.continuousOn, ?_⟩
    · change inl '' V ∈ 𝓝 (inl b)
      rw [← isOpenEmbedding_inl.map_nhds_eq b]
      exact Filter.image_mem_map hVnhds
    · rintro _ ⟨u, hu, rfl⟩
      exact hWS (hVW hu)
  · refine ⟨upTo n, (isOpen_upTo n).mem_nhds (le_rfl : n ≤ n),
      (isPathConnected_upTo n).isConnected.isPreconnected, ?_⟩
    intro w hw
    rcases w with b | k
    · exact hWS (hW.2.2 ⟨n, hzW⟩ b)
    · exact hWS (hW.2.1 n k hw hzW)

/-- `OpenNatExtension B` is locally path connected if and only if `B` is locally path
connected. -/
theorem locallyPathConnectedSpace_iff :
    LocallyPathConnectedSpace (OpenNatExtension B) ↔ LocallyPathConnectedSpace B := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.locallyPathConnectedSpace, fun _ ↦ ?_⟩
  constructor
  intro z
  rw [hasBasis_self]
  intro S hS
  obtain ⟨W, hWS, hW, hzW⟩ := mem_nhds_iff.1 hS
  rcases z with b | n
  · obtain ⟨V, hVnhds, hVpc, hVW⟩ :=
      (hasBasis_self.1 (LocallyPathConnectedSpace.path_connected_basis b)) (inl ⁻¹' W)
        (hW.1.mem_nhds hzW)
    refine ⟨inl '' V, ?_, hVpc.image continuous_inl, ?_⟩
    · change inl '' V ∈ 𝓝 (inl b)
      rw [← isOpenEmbedding_inl.map_nhds_eq b]
      exact Filter.image_mem_map hVnhds
    · rintro _ ⟨u, hu, rfl⟩
      exact hWS (hVW hu)
  · refine ⟨upTo n, (isOpen_upTo n).mem_nhds (le_rfl : n ≤ n), isPathConnected_upTo n, ?_⟩
    intro w hw
    rcases w with b | k
    · exact hWS (hW.2.2 ⟨n, hzW⟩ b)
    · exact hWS (hW.2.1 n k hw hzW)

/-- If `B` is not locally arc connected, then `OpenNatExtension B` is not locally arc connected. -/
theorem not_locallyArcConnectedSpace_of_not (h : ¬LocallyArcConnectedSpace B) :
    ¬LocallyArcConnectedSpace (OpenNatExtension B) := by
  intro h'
  apply h
  refine ⟨fun b U hU hbU ↦ ?_⟩
  obtain ⟨V, hVopen, hbV, hVU, hVarc⟩ :=
    h'.exists_open (inl b) (inl '' U) (isOpenEmbedding_inl.isOpenMap U hU) ⟨b, hbU, rfl⟩
  refine ⟨inl ⁻¹' V, hVopen.preimage continuous_inl, hbV, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨y, hyU, hyx⟩ := hVU hx
    rwa [← inl_injective hyx]
  · refine ⟨fun x y hxy ↦ ?_⟩
    have hne : (⟨inl x.val, x.property⟩ : V) ≠ ⟨inl y.val, y.property⟩ := fun heq ↦
      hxy (Subtype.ext (inl_injective (congrArg Subtype.val heq)))
    obtain ⟨p, hp⟩ :=
      hVarc.exists_injective_path ⟨inl x.val, x.property⟩ ⟨inl y.val, y.property⟩ hne
    have hsub : ∀ t, ∃ u, inl u = (p t).val := fun t ↦ by
      obtain ⟨u, _, hu⟩ := hVU (p t).property
      exact ⟨u, hu⟩
    choose q hq using hsub
    have hq_cont : Continuous q := by
      rw [isOpenEmbedding_inl.isEmbedding.continuous_iff]
      have hcomp : inl ∘ q = fun t ↦ (p t).val := funext hq
      rw [hcomp]
      exact continuous_subtype_val.comp p.continuous
    have hqV : ∀ t, q t ∈ inl ⁻¹' V := fun t ↦ by
      change inl (q t) ∈ V
      rw [hq t]
      exact (p t).property
    have hq0 : q 0 = x.val :=
      inl_injective ((hq 0).trans (congrArg Subtype.val p.source))
    have hq1 : q 1 = y.val :=
      inl_injective ((hq 1).trans (congrArg Subtype.val p.target))
    refine ⟨{ toFun := fun t ↦ ⟨q t, hqV t⟩
              continuous_toFun := hq_cont.subtype_mk _
              source' := Subtype.ext hq0
              target' := Subtype.ext hq1 },
      fun t₁ t₂ ht ↦ hp (Subtype.ext ((hq t₁).symm.trans
        ((congrArg (fun v : inl ⁻¹' V ↦ inl v.val) ht).trans (hq t₂))))⟩

/-- `OpenNatExtension B` is scattered if and only if `B` is scattered. -/
theorem scatteredSpace_iff : ScatteredSpace (OpenNatExtension B) ↔ ScatteredSpace B := by
  classical
  refine ⟨fun _ ↦ ScatteredSpace.of_injective inl_injective continuous_inl,
    fun hS ↦ ⟨fun S hpp ↦ ?_⟩⟩
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
  by_cases hB : (inl ⁻¹' S).Nonempty
  · obtain ⟨b, hbS, U, hU, hUiso⟩ := ScatteredSpace.exists_isolated hB
    obtain ⟨V, hVU, hV, hbV⟩ := mem_nhds_iff.1 hU
    obtain ⟨w, ⟨hwV, hwS⟩, hwb⟩ := (accPt_iff_nhds.1 (hpp (inl b) hbS)) (inl '' V)
      ((isOpenEmbedding_inl.isOpenMap V hV).mem_nhds ⟨b, hbV, rfl⟩)
    obtain ⟨y, hyV, rfl⟩ := hwV
    exact hwb (congrArg inl (hUiso ⟨hVU hyV, hwS⟩))
  · have hnat : ∃ n : ℕ, inr n ∈ S := by
      rcases z with b | n
      · exact (hB ⟨b, hz⟩).elim
      · exact ⟨n, hz⟩
    let m : ℕ := Nat.find hnat
    have hmS : inr m ∈ S := Nat.find_spec hnat
    obtain ⟨w, ⟨hwU, hwS⟩, hwm⟩ := (accPt_iff_nhds.1 (hpp (inr m) hmS)) (upTo m)
      ((isOpen_upTo m).mem_nhds (le_rfl : m ≤ m))
    rcases w with b | k
    · exact hB ⟨b, hwS⟩
    · have hkm : k ≤ m := hwU
      have hmk : m ≤ k := Nat.find_min' hnat hwS
      exact hwm (congrArg inr (le_antisymm hkm hmk))

/-- `OpenNatExtension B` is scattered whenever `B` is scattered. -/
instance scatteredSpace [ScatteredSpace B] : ScatteredSpace (OpenNatExtension B) :=
  scatteredSpace_iff.2 inferInstance

/-- Helper: injective path from `inl b` to `inr n` when `B` is arc connected and nontrivial. -/
private theorem exists_injective_path_inl_inr [Nontrivial B] [ArcConnectedSpace B]
    (b : B) (n : ℕ) :
    ∃ p : Path (inl b) (inr n), Function.Injective p := by
  obtain ⟨b', hbb'⟩ := exists_ne b
  obtain ⟨α, hα⟩ := ArcConnectedSpace.exists_injective_path b b' hbb'.symm
  let g : unitInterval → OpenNatExtension B := fun t ↦ if t.val < 1 then inl (α t) else inr n
  have hg_cont : Continuous g := by
    rw [continuous_def]
    intro W hW
    by_cases hmeet : ∃ k : ℕ, inr k ∈ W
    · by_cases hnW : inr n ∈ W
      · have hpre : g ⁻¹' W = univ := by
          ext t
          simp only [mem_preimage, mem_univ, iff_true, g]
          split_ifs
          · exact hW.2.2 hmeet _
          · exact hnW
        rw [hpre]
        exact isOpen_univ
      · have hpre : g ⁻¹' W = { t : unitInterval | t.val < 1 } := by
          ext t
          simp only [mem_preimage, mem_ofPred_eq, g]
          split_ifs with hlt
          · exact ⟨fun _ ↦ hlt, fun _ ↦ hW.2.2 hmeet _⟩
          · exact ⟨fun h ↦ (hnW h).elim, fun h ↦ (hlt h).elim⟩
        rw [hpre]
        exact isOpen_lt continuous_subtype_val continuous_const
    · push Not at hmeet
      have hpre : g ⁻¹' W = { t : unitInterval | t.val < 1 } ∩ α ⁻¹' (inl ⁻¹' W) := by
        ext t
        simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, g]
        split_ifs with hlt
        · exact ⟨fun h ↦ ⟨hlt, h⟩, fun ⟨_, h⟩ ↦ h⟩
        · exact ⟨fun h ↦ (hmeet n h).elim, fun ⟨h, _⟩ ↦ (hlt h).elim⟩
      rw [hpre]
      exact (isOpen_lt continuous_subtype_val continuous_const).inter (hW.1.preimage α.continuous)
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h
    dsimp only [g] at h
    split_ifs at h with h1 h2 h2
    · exact hα (inl_injective h)
    · exact (inl_ne_inr _ _ h).elim
    · exact (inl_ne_inr _ _ h.symm).elim
    · exact Subtype.ext (le_antisymm (t₁.property.2.trans (le_of_not_gt h2))
        (t₂.property.2.trans (le_of_not_gt h1)))
  refine ⟨{ toFun := g
            continuous_toFun := hg_cont
            source' := by simp [g, α.source]
            target' := by simp [g] }, hg_inj⟩

/-- `OpenNatExtension B` is arc connected whenever `B` is nontrivial and arc connected. -/
instance arcConnectedSpace [Nontrivial B] [ArcConnectedSpace B] :
    ArcConnectedSpace (OpenNatExtension B) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  rcases z₁ with b₁ | m <;> rcases z₂ with b₂ | n
  · have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg inl h)
    obtain ⟨α, hα⟩ := ArcConnectedSpace.exists_injective_path b₁ b₂ hb
    exact ⟨α.map continuous_inl, inl_injective.comp hα⟩
  · exact exists_injective_path_inl_inr b₁ n
  · obtain ⟨p, hp⟩ := exists_injective_path_inl_inr b₂ m
    refine ⟨p.symm, fun t₁ t₂ h ↦ ?_⟩
    have h1 := hp h
    exact Subtype.ext (by
      have := congrArg Subtype.val h1
      change 1 - t₁.val = 1 - t₂.val at this
      linarith)
  · have hmn : m ≠ n := fun h ↦ hne (congrArg inr h)
    obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne B
    obtain ⟨α, hα⟩ := ArcConnectedSpace.exists_injective_path b₁ b₂ hb
    let g : unitInterval → OpenNatExtension B := fun t ↦
      if t.val = 0 then inr m else if t.val = 1 then inr n else inl (α t)
    have hg_cont : Continuous g := by
      rw [continuous_def]
      intro W hW
      by_cases hmeet : ∃ k : ℕ, inr k ∈ W
      · by_cases hmW : inr m ∈ W <;> by_cases hnW : inr n ∈ W
        · have hpre : g ⁻¹' W = univ := by
            ext t
            simp only [mem_preimage, mem_univ, iff_true, g]
            split_ifs
            · exact hmW
            · exact hnW
            · exact hW.2.2 hmeet _
          rw [hpre]
          exact isOpen_univ
        · have hpre : g ⁻¹' W = { t : unitInterval | t.val < 1 } := by
            ext t
            simp only [mem_preimage, mem_ofPred_eq, g]
            split_ifs with h0 h1
            · exact ⟨fun _ ↦ by linarith, fun _ ↦ hmW⟩
            · exact ⟨fun h ↦ (hnW h).elim, fun h ↦ (h.ne h1).elim⟩
            · exact ⟨fun _ ↦ lt_of_le_of_ne t.property.2 h1, fun _ ↦ hW.2.2 hmeet _⟩
          rw [hpre]
          exact isOpen_lt continuous_subtype_val continuous_const
        · have hpre : g ⁻¹' W = { t : unitInterval | 0 < t.val } := by
            ext t
            simp only [mem_preimage, mem_ofPred_eq, g]
            split_ifs with h0 h1
            · exact ⟨fun h ↦ (hmW h).elim, fun h ↦ (h.ne' h0).elim⟩
            · exact ⟨fun _ ↦ by linarith, fun _ ↦ hnW⟩
            · exact ⟨fun _ ↦ lt_of_le_of_ne t.property.1 (Ne.symm h0), fun _ ↦ hW.2.2 hmeet _⟩
          rw [hpre]
          exact isOpen_lt continuous_const continuous_subtype_val
        · have hpre : g ⁻¹' W = { t : unitInterval | 0 < t.val ∧ t.val < 1 } := by
            ext t
            simp only [mem_preimage, mem_ofPred_eq, g]
            split_ifs with h0 h1
            · exact ⟨fun h ↦ (hmW h).elim, fun ⟨h, _⟩ ↦ (h.ne' h0).elim⟩
            · exact ⟨fun h ↦ (hnW h).elim, fun ⟨_, h⟩ ↦ (h.ne h1).elim⟩
            · exact ⟨fun _ ↦ ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0),
                lt_of_le_of_ne t.property.2 h1⟩, fun _ ↦ hW.2.2 hmeet _⟩
          rw [hpre]
          exact (isOpen_lt continuous_const continuous_subtype_val).inter
            (isOpen_lt continuous_subtype_val continuous_const)
      · push Not at hmeet
        have hpre : g ⁻¹' W =
            ({ t : unitInterval | 0 < t.val } ∩ { t : unitInterval | t.val < 1 }) ∩
              α ⁻¹' (inl ⁻¹' W) := by
          ext t
          simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, g]
          split_ifs with h0 h1
          · exact ⟨fun h ↦ (hmeet m h).elim, fun ⟨⟨h, _⟩, _⟩ ↦ (h.ne' h0).elim⟩
          · exact ⟨fun h ↦ (hmeet n h).elim, fun ⟨⟨_, h⟩, _⟩ ↦ (h.ne h1).elim⟩
          · exact ⟨fun h ↦ ⟨⟨lt_of_le_of_ne t.property.1 (Ne.symm h0),
              lt_of_le_of_ne t.property.2 h1⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩
        rw [hpre]
        exact ((isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)).inter (hW.1.preimage α.continuous)
    have hg_inj : Function.Injective g := by
      intro t₁ t₂ h
      dsimp only [g] at h
      split_ifs at h with h10 h20 h21 h11 h20' h21' h20'' h21''
      · exact Subtype.ext (h10.trans h20.symm)
      · exact (hmn (inr_injective h)).elim
      · exact (inl_ne_inr _ _ h.symm).elim
      · exact (hmn (inr_injective h).symm).elim
      · exact Subtype.ext (h11.trans h21'.symm)
      · exact (inl_ne_inr _ _ h.symm).elim
      · exact (inl_ne_inr _ _ h).elim
      · exact (inl_ne_inr _ _ h).elim
      · exact hα (inl_injective h)
    exact ⟨{ toFun := g
             continuous_toFun := hg_cont
             source' := by simp [g]; rfl
             target' := by simp [g]; rfl }, hg_inj⟩

/-- If `B` admits a continuous map with countable fibres into a totally path-disconnected space,
then `OpenNatExtension B` is not arc connected. -/
theorem not_arcConnectedSpace_of_tpd_map {T : Type*} [TopologicalSpace T]
    [TotallyPathDisconnectedSpace T] (f : B → T) (hf : Continuous f)
    (hcnt : ∀ t : T, (f ⁻¹' {t}).Countable) :
    ¬ArcConnectedSpace (OpenNatExtension B) := by
  intro hArc
  obtain ⟨γ, hγ⟩ := hArc.exists_injective_path (inr 0) (inr 1) (fun h ↦ by cases inr_injective h)
  let W : Set unitInterval := γ ⁻¹' range (inl : B → OpenNatExtension B)
  have hWopen : IsOpen W := isOpenEmbedding_inl.isOpen_range.preimage γ.continuous
  have hWcompl_cnt : Wᶜ.Countable := by
    have hsub : Wᶜ ⊆ γ ⁻¹' range (inr : ℕ → OpenNatExtension B) := by
      intro t ht
      change γ t ∉ range inl at ht
      rcases h : γ t with b | k
      · exact (ht ⟨b, h.symm⟩).elim
      · exact ⟨k, h.symm⟩
    exact ((countable_range inr).preimage hγ).mono hsub
  have hWne : W.Nonempty := by
    by_contra hWe
    rw [not_nonempty_iff_eq_empty] at hWe
    have huniv_cnt : (univ : Set unitInterval).Countable := by
      simpa [hWe] using hWcompl_cnt
    have hcard : #unitInterval ≤ ℵ₀ := by
      rw [← Cardinal.mk_univ, Cardinal.le_aleph0_iff_set_countable]
      exact huniv_cnt
    rw [Cardinal.mk_unitInterval] at hcard
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
  obtain ⟨t₀, ht₀⟩ := hWne
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.1 hWopen t₀ ht₀
  have hex : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ t : unitInterval, a ≤ t.val ∧ t.val ≤ b → t ∈ W := by
    by_cases h1 : t₀.val < 1
    · refine ⟨t₀.val, min 1 (t₀.val + ε / 2), t₀.property.1,
        lt_min h1 (by linarith), min_le_left _ _, fun t ht ↦ hball ?_⟩
      change |t.val - t₀.val| < ε
      rw [abs_lt]
      have htb : t.val ≤ t₀.val + ε / 2 := ht.2.trans (min_le_right _ _)
      constructor <;> linarith [ht.1]
    · have ht01 : t₀.val = 1 := le_antisymm t₀.property.2 (le_of_not_gt h1)
      refine ⟨max 0 (1 - ε / 2), 1, le_max_left _ _,
        max_lt zero_lt_one (by linarith), le_rfl, fun t ht ↦ hball ?_⟩
      change |t.val - t₀.val| < ε
      rw [ht01, abs_lt]
      have hta : 1 - ε / 2 ≤ t.val := (le_max_right _ _).trans ht.1
      constructor <;> linarith [ht.2]
  obtain ⟨a, b, ha0, hab, hb1, hIccW⟩ := hex
  let seg : unitInterval → unitInterval := fun s ↦
    ⟨a + s.val * (b - a),
      by nlinarith [s.property.1, s.property.2],
      by nlinarith [s.property.1, s.property.2]⟩
  have hseg_cont : Continuous seg :=
    (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
  have hseg_inj : Function.Injective seg := fun s₁ s₂ h ↦ by
    have hval : a + s₁.val * (b - a) = a + s₂.val * (b - a) := congrArg Subtype.val h
    have hmul : (s₁.val - s₂.val) * (b - a) = 0 := by linarith
    rcases mul_eq_zero.1 hmul with hs | hba
    · exact Subtype.ext (by linarith)
    · linarith
  have hseg_mem : ∀ s : unitInterval, ∃ u : B, inl u = γ (seg s) := fun s ↦
    hIccW (seg s) ⟨by dsimp only [seg]; nlinarith [s.property.1],
      by dsimp only [seg]; nlinarith [s.property.2]⟩
  choose g hg using hseg_mem
  have hg_cont : Continuous g := by
    rw [isOpenEmbedding_inl.isEmbedding.continuous_iff]
    have hcomp : inl ∘ g = fun s ↦ γ (seg s) := funext hg
    rw [hcomp]
    exact γ.continuous.comp hseg_cont
  have hg_inj : Function.Injective g := fun s₁ s₂ h ↦
    hseg_inj (hγ ((hg s₁).symm.trans ((congrArg inl h).trans (hg s₂))))
  have hconst : ∀ s : unitInterval, f (g s) = f (g 0) := fun s ↦ by
    let p : Path (f (g 0)) (f (g s)) :=
      { toFun := fun u ↦ f (g ⟨u.val * s.val,
          mul_nonneg u.property.1 s.property.1,
          by nlinarith [u.property.1, u.property.2, s.property.1, s.property.2]⟩)
        continuous_toFun := hf.comp (hg_cont.comp
          ((continuous_subtype_val.mul continuous_const).subtype_mk _))
        source' := by
          have h0 : (⟨(0 : unitInterval).val * s.val,
              mul_nonneg (0 : unitInterval).property.1 s.property.1,
              by nlinarith [(0 : unitInterval).property.1, (0 : unitInterval).property.2,
                s.property.1, s.property.2]⟩ : unitInterval) = 0 := Subtype.ext (by simp)
          exact congrArg (fun x ↦ f (g x)) h0
        target' := by
          have h1 : (⟨(1 : unitInterval).val * s.val,
              mul_nonneg (1 : unitInterval).property.1 s.property.1,
              by nlinarith [(1 : unitInterval).property.1, (1 : unitInterval).property.2,
                s.property.1, s.property.2]⟩ : unitInterval) = s := Subtype.ext (by simp)
          exact congrArg (fun x ↦ f (g x)) h1 }
    exact (TotallyPathDisconnectedSpace.eq_of_joined _ _ ⟨p⟩).symm
  have hsub : range g ⊆ f ⁻¹' {f (g 0)} := by
    rintro _ ⟨s, rfl⟩
    exact hconst s
  have hcnt_range : (range g).Countable := (hcnt (f (g 0))).mono hsub
  have huniv_cnt : (univ : Set unitInterval).Countable := by
    have : univ = g ⁻¹' range g := by ext s; simp
    rw [this]
    exact hcnt_range.preimage hg_inj
  have hcard : #unitInterval ≤ ℵ₀ := by
    rw [← Cardinal.mk_univ, Cardinal.le_aleph0_iff_set_countable]
    exact huniv_cnt
  rw [Cardinal.mk_unitInterval] at hcard
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard

end OpenNatExtension

end TopologyByExample
