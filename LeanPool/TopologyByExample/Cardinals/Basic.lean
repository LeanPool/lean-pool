/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.DiscreteQuotient
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
public import LeanPool.TopologyByExample.Theorems.GridProperties

/-!
# Topological cardinal functions: definitions, characterizations, and invariance

This module defines the classical suite of topological cardinal functions for an arbitrary
topological space `(X : Type u) [TopologicalSpace X]`, following the standard Juhász–Hodel
convention with an `ℵ₀` floor so that every invariant is an infinite cardinal and the classical
inequalities hold uniformly without finite-space exceptions.

## Main definitions

* **Classic Six:**
  * `TopologyByExample.Cardinals.card`: cardinality `max ℵ₀ #X` (equals `#X` on infinite spaces).
  * `TopologyByExample.Cardinals.weight`: weight `w(X)`.
  * `TopologyByExample.Cardinals.density`: density `d(X)`.
  * `TopologyByExample.Cardinals.cellularity`: cellularity `c(X)`.
  * `TopologyByExample.Cardinals.lindelofDegree`: Lindelöf degree `L(X)`.
  * `TopologyByExample.Cardinals.character`: character `χ(X)` (from `localCharacter`).
* **Extended classical invariants:**
  * `TopologyByExample.Cardinals.piWeight` (`πw`), `networkWeight` (`nw`),
    `piCharacter` (`πχ`), `pseudocharacter` (`ψ`), `tightness` (`t`), `spread` (`s`),
    `extent` (`e`), `hereditaryDensity` (`hd`), and `hereditaryLindelof` (`hL`).
* **Bridges and invariance:**
  Exact equivalences between `f X = ℵ₀` (and `f X ≤ 𝔠`) and the corresponding binary properties
  (`Countable`, `SecondCountableTopology`, `SeparableSpace`, `LindelofSpace`,
  `FirstCountableTopology`, countable chain condition, countable tightness, etc.), together with
  homeomorphism invariance (`e : X ≃ₜ Y → f X = f Y`).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set TopologicalSpace Topology Cardinal Filter

namespace TopologyByExample.Cardinals

universe u v

variable {X : Type u} {Y : Type u}

/-! ### Cardinality -/

/-- The `ℵ₀`-floored cardinality `max ℵ₀ #X` of a topological space `X`. -/
noncomputable def card (X : Type u) : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u}) #X

/-- Cardinality is always at least `ℵ₀`. -/
theorem aleph0_le_card (X : Type u) : (ℵ₀ : Cardinal.{u}) ≤ card X :=
  le_max_left _ _

/-- The underlying cardinality `#X` is at most `card X`. -/
theorem mk_le_card (X : Type u) : #X ≤ card X :=
  le_max_right _ _

/-- On an infinite space, `card X` coincides with `#X`. -/
theorem card_eq_mk (X : Type u) [Infinite X] : card X = #X :=
  max_eq_right (Cardinal.aleph0_le_mk X)

/-- `card X ≤ κ` for `ℵ₀ ≤ κ` iff `#X ≤ κ`. -/
theorem card_le_iff {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) ≤ κ) :
    card X ≤ κ ↔ #X ≤ κ := by
  simp [card, hκ]

/-- `card X = ℵ₀` iff `X` is countable. -/
theorem card_eq_aleph0_iff : card X = (ℵ₀ : Cardinal.{u}) ↔ Countable X := by
  rw [le_antisymm_iff, and_iff_left (aleph0_le_card X), card_le_iff le_rfl,
    Cardinal.mk_le_aleph0_iff]

/-- `card X ≤ 𝔠` iff `#X ≤ 𝔠`. -/
theorem card_le_continuum_iff : card X ≤ (𝔠 : Cardinal.{u}) ↔ #X ≤ (𝔠 : Cardinal.{u}) :=
  card_le_iff Cardinal.aleph0_lt_continuum.le

/-- `card` is invariant under bijections (in particular, homeomorphisms). -/
theorem card_congr (e : X ≃ Y) : card X = card Y := by
  simp only [card, Cardinal.mk_congr e]

variable [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Weight -/

/-- The weight `w(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def weight (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u})
    (sInf {κ : Cardinal.{u} | ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = κ})

/-- Weight is always at least `ℵ₀`. -/
theorem aleph0_le_weight (X : Type u) [TopologicalSpace X] : (ℵ₀ : Cardinal.{u}) ≤ weight X :=
  le_max_left _ _

private theorem weightSet_nonempty (X : Type u) [TopologicalSpace X] :
    {κ : Cardinal.{u} | ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = κ}.Nonempty :=
  ⟨#{U : Set X | IsOpen U}, {U : Set X | IsOpen U}, isTopologicalBasis_opens, rfl⟩

/-- Every topological space has a basis of cardinality at most `weight X`. -/
theorem exists_basis_mk_le_weight (X : Type u) [TopologicalSpace X] :
    ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B ≤ weight X := by
  have hmem := csInf_mem (weightSet_nonempty X)
  rcases hmem with ⟨B, hB, hcard⟩
  exact ⟨B, hB, hcard.symm ▸ le_max_right _ _⟩

/-- Every basis has cardinality at least the raw weight, hence `weight X ≤ max ℵ₀ #B`. -/
theorem weight_le_of_isTopologicalBasis {B : Set (Set X)} (hB : IsTopologicalBasis B) :
    weight X ≤ max (ℵ₀ : Cardinal.{u}) #B := by
  apply max_le_max_left
  exact csInf_le (OrderBot.bddBelow _) ⟨B, hB, rfl⟩

/-- Characterization of `weight X ≤ κ` for an infinite cardinal `κ`. -/
theorem weight_le_iff {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) ≤ κ) :
    weight X ≤ κ ↔ ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B ≤ κ := by
  constructor
  · intro h
    obtain ⟨B, hB, hle⟩ := exists_basis_mk_le_weight X
    exact ⟨B, hB, hle.trans h⟩
  · rintro ⟨B, hB, hle⟩
    exact (weight_le_of_isTopologicalBasis hB).trans (max_le hκ hle)

/-- `weight X = ℵ₀` iff `X` is second countable. -/
theorem weight_eq_aleph0_iff : weight X = (ℵ₀ : Cardinal.{u}) ↔ SecondCountableTopology X := by
  rw [le_antisymm_iff, and_iff_left (aleph0_le_weight X), weight_le_iff le_rfl]
  constructor
  · rintro ⟨B, hB, hle⟩
    have hcnt : B.Countable := Cardinal.le_aleph0_iff_set_countable.mp hle
    exact ⟨⟨B, hcnt, hB.eq_generateFrom⟩⟩
  · intro h
    obtain ⟨B, hcnt, _, hB⟩ := exists_countable_basis X
    exact ⟨B, hB, Cardinal.le_aleph0_iff_set_countable.mpr hcnt⟩

/-- `weight X ≤ 𝔠` iff `WeightAtMostContinuum X`. -/
theorem weight_le_continuum_iff :
    weight X ≤ (𝔠 : Cardinal.{u}) ↔ TopologyByExample.WeightAtMostContinuum X := by
  rw [weight_le_iff Cardinal.aleph0_lt_continuum.le]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.out⟩

/-- Weight is invariant under homeomorphism. -/
theorem weight_homeomorph (e : X ≃ₜ Y) : weight X = weight Y := by
  have hle : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B],
      (A ≃ₜ B) → weight A ≤ weight B := by
    intro A B _ _ f
    rw [weight_le_iff (aleph0_le_weight B)]
    obtain ⟨C, hC, hcard⟩ := exists_basis_mk_le_weight B
    refine ⟨(fun U ↦ f ⁻¹' U) '' C, ?_, (Cardinal.mk_image_le).trans hcard⟩
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact (hC.isOpen hU).preimage f.continuous
    · intro a U haU hUopen
      have hVopen : IsOpen (f.symm ⁻¹' U) := hUopen.preimage f.symm.continuous
      have hfa : f a ∈ f.symm ⁻¹' U := by simpa using haU
      obtain ⟨V, hVC, hfaV, hVsub⟩ := hC.exists_subset_of_mem_open hfa hVopen
      refine ⟨f ⁻¹' V, ⟨V, hVC, rfl⟩, hfaV, ?_⟩
      intro x hx
      have := hVsub hx
      simpa using this
  exact le_antisymm (hle e) (hle e.symm)

/-! ### Density -/

/-- The density `d(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def density (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u}) (sInf {κ : Cardinal.{u} | ∃ D : Set X, Dense D ∧ #D = κ})

/-- Density is always at least `ℵ₀`. -/
theorem aleph0_le_density (X : Type u) [TopologicalSpace X] : (ℵ₀ : Cardinal.{u}) ≤ density X :=
  le_max_left _ _

private theorem densitySet_nonempty (X : Type u) [TopologicalSpace X] :
    {κ : Cardinal.{u} | ∃ D : Set X, Dense D ∧ #D = κ}.Nonempty :=
  ⟨#(Set.univ : Set X), Set.univ, dense_univ, rfl⟩

/-- Every topological space has a dense subset of cardinality at most `density X`. -/
theorem exists_dense_mk_le_density (X : Type u) [TopologicalSpace X] :
    ∃ D : Set X, Dense D ∧ #D ≤ density X := by
  have hmem := csInf_mem (densitySet_nonempty X)
  rcases hmem with ⟨D, hD, hcard⟩
  exact ⟨D, hD, hcard.symm ▸ le_max_right _ _⟩

/-- Every dense subset gives an upper bound on `density X`. -/
theorem density_le_of_dense {D : Set X} (hD : Dense D) :
    density X ≤ max (ℵ₀ : Cardinal.{u}) #D := by
  apply max_le_max_left
  exact csInf_le (OrderBot.bddBelow _) ⟨D, hD, rfl⟩

/-- Characterization of `density X ≤ κ` for an infinite cardinal `κ`. -/
theorem density_le_iff {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) ≤ κ) :
    density X ≤ κ ↔ ∃ D : Set X, Dense D ∧ #D ≤ κ := by
  constructor
  · intro h
    obtain ⟨D, hD, hle⟩ := exists_dense_mk_le_density X
    exact ⟨D, hD, hle.trans h⟩
  · rintro ⟨D, hD, hle⟩
    exact (density_le_of_dense hD).trans (max_le hκ hle)

/-- `density X = ℵ₀` iff `X` is separable. -/
theorem density_eq_aleph0_iff : density X = (ℵ₀ : Cardinal.{u}) ↔ SeparableSpace X := by
  rw [le_antisymm_iff, and_iff_left (aleph0_le_density X), density_le_iff le_rfl]
  constructor
  · rintro ⟨D, hD, hle⟩
    exact ⟨⟨D, Cardinal.le_aleph0_iff_set_countable.mp hle, hD⟩⟩
  · intro h
    obtain ⟨D, hcnt, hD⟩ := exists_countable_dense X
    exact ⟨D, hD, Cardinal.le_aleph0_iff_set_countable.mpr hcnt⟩

/-- Density is invariant under homeomorphism. -/
theorem density_homeomorph (e : X ≃ₜ Y) : density X = density Y := by
  have hle : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B],
      (A ≃ₜ B) → density A ≤ density B := by
    intro A B _ _ f
    rw [density_le_iff (aleph0_le_density B)]
    obtain ⟨D, hD, hcard⟩ := exists_dense_mk_le_density B
    refine ⟨f.symm '' D, ?_, (Cardinal.mk_image_le).trans hcard⟩
    exact f.symm.surjective.denseRange.dense_image f.symm.continuous hD
  exact le_antisymm (hle e) (hle e.symm)

/-! ### Cellularity -/

/-- The cellularity `c(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def cellularity (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u})
    (sSup {κ : Cardinal.{u} | ∃ U : Set (Set X),
      (∀ u ∈ U, IsOpen u ∧ u.Nonempty) ∧ U.PairwiseDisjoint id ∧ #U = κ})

/-- Cellularity is always at least `ℵ₀`. -/
theorem aleph0_le_cellularity (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ cellularity X :=
  le_max_left _ _

private theorem cellularitySet_bddAbove (X : Type u) [TopologicalSpace X] :
    BddAbove {κ : Cardinal.{u} | ∃ U : Set (Set X),
      (∀ u ∈ U, IsOpen u ∧ u.Nonempty) ∧ U.PairwiseDisjoint id ∧ #U = κ} := by
  refine ⟨#(Set X), ?_⟩
  rintro κ ⟨U, -, -, rfl⟩
  exact Cardinal.mk_set_le U

/-- Any pairwise disjoint family of nonempty open sets has cardinality at most `cellularity X`. -/
theorem mk_le_cellularity {U : Set (Set X)} (hopen : ∀ u ∈ U, IsOpen u ∧ u.Nonempty)
    (hdisj : U.PairwiseDisjoint id) : #U ≤ cellularity X :=
  (le_csSup (cellularitySet_bddAbove X) ⟨U, hopen, hdisj, rfl⟩).trans (le_max_right _ _)

/-- Characterization of `cellularity X ≤ κ` for an infinite cardinal `κ`. -/
theorem cellularity_le_iff {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) ≤ κ) :
    cellularity X ≤ κ ↔
      ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u ∧ u.Nonempty) → U.PairwiseDisjoint id → #U ≤ κ := by
  constructor
  · intro h U hopen hdisj
    exact (mk_le_cellularity hopen hdisj).trans h
  · intro h
    refine max_le hκ (csSup_le ?_ ?_)
    · exact ⟨0, ∅, by simp, by simp, by simp⟩
    · rintro μ ⟨U, hopen, hdisj, rfl⟩
      exact h U hopen hdisj

/-- `cellularity X = ℵ₀` iff `X` satisfies the countable chain condition. -/
theorem cellularity_eq_aleph0_iff :
    cellularity X = (ℵ₀ : Cardinal.{u}) ↔
      ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
        S.Countable := by
  rw [le_antisymm_iff, and_iff_left (aleph0_le_cellularity X), cellularity_le_iff le_rfl]
  simp_rw [Cardinal.le_aleph0_iff_set_countable]

/-- Cellularity is invariant under homeomorphism. -/
theorem cellularity_homeomorph (e : X ≃ₜ Y) : cellularity X = cellularity Y := by
  have hle : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B],
      (A ≃ₜ B) → cellularity A ≤ cellularity B := by
    intro A B _ _ f
    rw [cellularity_le_iff (aleph0_le_cellularity B)]
    intro U hopen hdisj
    let V : Set (Set B) := (fun u ↦ f '' u) '' U
    have hVopen : ∀ v ∈ V, IsOpen v ∧ v.Nonempty := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨f.isOpenMap u (hopen u hu).1, (hopen u hu).2.image f⟩
    have hVdisj : V.PairwiseDisjoint id := by
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hne
      have hne' : u₁ ≠ u₂ := fun h ↦ hne (congrArg (f '' ·) h)
      exact Set.disjoint_image_of_injective f.injective (hdisj hu₁ hu₂ hne')
    have hinj : Set.InjOn (fun u : Set A ↦ f '' u) U :=
      fun u₁ _ u₂ _ h ↦ f.injective.image_injective h
    calc
      #U = #V := (Cardinal.mk_image_eq_of_injOn _ _ hinj).symm
      _ ≤ cellularity B := mk_le_cellularity hVopen hVdisj
  exact le_antisymm (hle e) (hle e.symm)

/-! ### Lindelöf degree -/

/-- The Lindelöf degree `L(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def lindelofDegree (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u})
    (sInf {κ : Cardinal.{u} | ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) →
      ⋃₀ U = Set.univ → ∃ V ⊆ U, #V ≤ κ ∧ ⋃₀ V = Set.univ})

/-- Lindelöf degree is always at least `ℵ₀`. -/
theorem aleph0_le_lindelofDegree (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ lindelofDegree X :=
  le_max_left _ _

private theorem lindelofSet_nonempty (X : Type u) [TopologicalSpace X] :
    {κ : Cardinal.{u} | ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) →
      ⋃₀ U = Set.univ → ∃ V ⊆ U, #V ≤ κ ∧ ⋃₀ V = Set.univ}.Nonempty := by
  refine ⟨#(Set X), fun U _ hcov ↦ ⟨U, Subset.rfl, Cardinal.mk_set_le U, hcov⟩⟩

/-- Every open cover of `X` has a subcover of cardinality at most `lindelofDegree X`. -/
theorem exists_subcover_mk_le_lindelofDegree {U : Set (Set X)} (hopen : ∀ u ∈ U, IsOpen u)
    (hcov : ⋃₀ U = Set.univ) :
    ∃ V ⊆ U, #V ≤ lindelofDegree X ∧ ⋃₀ V = Set.univ := by
  have hmem := csInf_mem (lindelofSet_nonempty X)
  obtain ⟨V, hVU, hcard, hVcov⟩ := hmem U hopen hcov
  exact ⟨V, hVU, hcard.trans (le_max_right _ _), hVcov⟩

/-- Characterization of `lindelofDegree X ≤ κ` for an infinite cardinal `κ`. -/
theorem lindelofDegree_le_iff {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) ≤ κ) :
    lindelofDegree X ≤ κ ↔
      ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = Set.univ →
        ∃ V ⊆ U, #V ≤ κ ∧ ⋃₀ V = Set.univ := by
  constructor
  · intro h U hopen hcov
    obtain ⟨V, hVU, hcard, hVcov⟩ := exists_subcover_mk_le_lindelofDegree hopen hcov
    exact ⟨V, hVU, hcard.trans h, hVcov⟩
  · intro h
    exact max_le hκ (csInf_le (OrderBot.bddBelow _) h)

/-- Indexed-cover characterization of `lindelofDegree X ≤ κ` for an infinite cardinal `κ`. -/
theorem exists_indexed_subcover_of_lindelofDegree_le {ι : Type v} {κ : Cardinal.{u}}
    (hL : lindelofDegree X ≤ κ) {U : ι → Set X} (hopen : ∀ i, IsOpen (U i))
    (hcov : (⋃ i, U i) = Set.univ) :
    ∃ s : Set ι, Cardinal.lift.{u} #s ≤ Cardinal.lift.{v} κ ∧ (⋃ i ∈ s, U i) = Set.univ := by
  have hκ : (ℵ₀ : Cardinal.{u}) ≤ κ := (aleph0_le_lindelofDegree X).trans hL
  let 𝒰 : Set (Set X) := range U
  have h𝒰open : ∀ u ∈ 𝒰, IsOpen u := by rintro _ ⟨i, rfl⟩; exact hopen i
  have h𝒰cov : ⋃₀ 𝒰 = Set.univ := by rw [sUnion_range, hcov]
  obtain ⟨V, hVsub, hVcard, hVcov⟩ := (lindelofDegree_le_iff hκ).mp hL 𝒰 h𝒰open h𝒰cov
  choose g hg using fun v : V ↦ hVsub v.property
  refine ⟨range g, ?_, ?_⟩
  · calc
      Cardinal.lift.{u} #(range g) ≤ Cardinal.lift.{v} #V := Cardinal.mk_range_le_lift
      _ ≤ Cardinal.lift.{v} κ := Cardinal.lift_le.mpr hVcard
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx : x ∈ ⋃₀ V := by rw [hVcov]; trivial
    rcases mem_sUnion.mp hx with ⟨v, hv, hxv⟩
    exact ⟨g ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, (hg ⟨v, hv⟩).symm ▸ hxv⟩

/-- `lindelofDegree X = ℵ₀` iff `X` is a Lindelöf space. -/
theorem lindelofDegree_eq_aleph0_iff :
    lindelofDegree X = (ℵ₀ : Cardinal.{u}) ↔ LindelofSpace X := by
  rw [le_antisymm_iff, and_iff_left (aleph0_le_lindelofDegree X), lindelofDegree_le_iff le_rfl]
  constructor
  · intro h
    rw [← isLindelof_univ_iff, isLindelof_iff_countable_subcover]
    intro ι U hopen hcov
    let 𝒰 : Set (Set X) := range U
    have h𝒰open : ∀ u ∈ 𝒰, IsOpen u := by rintro _ ⟨i, rfl⟩; exact hopen i
    have h𝒰cov : ⋃₀ 𝒰 = Set.univ := by
      rw [sUnion_range]
      exact Set.univ_subset_iff.mp hcov
    obtain ⟨V, hVsub, hVcard, hVcov⟩ := h 𝒰 h𝒰open h𝒰cov
    choose g hg using fun v : V ↦ hVsub v.property
    have hVcnt : Countable V := Cardinal.mk_le_aleph0_iff.mp hVcard
    refine ⟨range g, countable_range g, ?_⟩
    intro x _
    have hx : x ∈ ⋃₀ V := by rw [hVcov]; trivial
    rcases mem_sUnion.mp hx with ⟨v, hv, hxv⟩
    exact mem_biUnion ⟨⟨v, hv⟩, rfl⟩ ((hg ⟨v, hv⟩).symm ▸ hxv)
  · intro h U hopen hcov
    have hL : IsLindelof (Set.univ : Set X) := isLindelof_univ
    rw [isLindelof_iff_countable_subcover] at hL
    obtain ⟨t, htcnt, htcov⟩ :=
      hL (fun u : U ↦ u.val) (fun u ↦ hopen u.val u.property) (by
        rw [← sUnion_eq_iUnion, hcov])
    refine ⟨Subtype.val '' t, by rintro _ ⟨u, -, rfl⟩; exact u.property, ?_, ?_⟩
    · exact Cardinal.le_aleph0_iff_set_countable.mpr (htcnt.image Subtype.val)
    · ext x
      simp only [mem_sUnion, mem_univ, iff_true]
      have hx := htcov (mem_univ x)
      rcases mem_iUnion₂.mp hx with ⟨u, hut, hxu⟩
      exact ⟨u.val, ⟨u, hut, rfl⟩, hxu⟩

/-- Lindelöf degree is invariant under homeomorphism. -/
theorem lindelofDegree_homeomorph (e : X ≃ₜ Y) : lindelofDegree X = lindelofDegree Y := by
  have hle : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B],
      (A ≃ₜ B) → lindelofDegree A ≤ lindelofDegree B := by
    intro A B _ _ f
    rw [lindelofDegree_le_iff (aleph0_le_lindelofDegree B)]
    intro U hopen hcov
    let 𝒲 : Set (Set B) := (fun u ↦ f '' u) '' U
    have h𝒲open : ∀ w ∈ 𝒲, IsOpen w := by
      rintro _ ⟨u, hu, rfl⟩; exact f.isOpenMap u (hopen u hu)
    have h𝒲cov : ⋃₀ 𝒲 = Set.univ := by
      ext y
      simp only [mem_sUnion, mem_univ, iff_true]
      have hy : f.symm y ∈ ⋃₀ U := by rw [hcov]; trivial
      rcases mem_sUnion.mp hy with ⟨u, hu, hyu⟩
      exact ⟨f '' u, ⟨u, hu, rfl⟩, ⟨f.symm y, hyu, f.apply_symm_apply y⟩⟩
    obtain ⟨V, hVsub, hVcard, hVcov⟩ :=
      exists_subcover_mk_le_lindelofDegree h𝒲open h𝒲cov
    refine ⟨(fun v ↦ f ⁻¹' v) '' V, ?_, (Cardinal.mk_image_le).trans hVcard, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      rcases hVsub hv with ⟨u, hu, rfl⟩
      simpa [Set.preimage_image_eq u f.injective] using hu
    · ext x
      simp only [mem_sUnion, mem_univ, iff_true]
      have hx : f x ∈ ⋃₀ V := by rw [hVcov]; trivial
      rcases mem_sUnion.mp hx with ⟨v, hv, hfxv⟩
      exact ⟨f ⁻¹' v, ⟨v, hv, rfl⟩, hfxv⟩
  exact le_antisymm (hle e) (hle e.symm)

/-! ### Character -/

/-- The local character `χ(x, X)` at a point `x : X`: least cardinality of an open
neighborhood base at `x`. -/
noncomputable def localCharacter (X : Type u) [TopologicalSpace X] (x : X) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ B : Set (Set X),
    (∀ b ∈ B, IsOpen b ∧ x ∈ b) ∧ (∀ U, IsOpen U → x ∈ U → ∃ b ∈ B, b ⊆ U) ∧ #B = κ}

private theorem localCharacterSet_nonempty (X : Type u) [TopologicalSpace X] (x : X) :
    {κ : Cardinal.{u} | ∃ B : Set (Set X),
      (∀ b ∈ B, IsOpen b ∧ x ∈ b) ∧ (∀ U, IsOpen U → x ∈ U → ∃ b ∈ B, b ⊆ U) ∧ #B = κ}.Nonempty :=
  ⟨#{U : Set X | IsOpen U ∧ x ∈ U}, {U : Set X | IsOpen U ∧ x ∈ U},
    fun _ h ↦ h, fun U hU hxU ↦ ⟨U, ⟨hU, hxU⟩, Subset.rfl⟩, rfl⟩

/-- Every point `x : X` has an open neighborhood base of cardinality `localCharacter X x`. -/
theorem exists_nhds_basis_mk_eq_localCharacter (x : X) :
    ∃ B : Set (Set X), (∀ b ∈ B, IsOpen b ∧ x ∈ b) ∧
      (∀ U, IsOpen U → x ∈ U → ∃ b ∈ B, b ⊆ U) ∧ #B = localCharacter X x :=
  csInf_mem (localCharacterSet_nonempty X x)

/-- Upper bound on `localCharacter X x` from any open neighborhood base at `x`. -/
theorem localCharacter_le_of_basis {x : X} {B : Set (Set X)}
    (hopen : ∀ b ∈ B, IsOpen b ∧ x ∈ b) (hbase : ∀ U, IsOpen U → x ∈ U → ∃ b ∈ B, b ⊆ U) :
    localCharacter X x ≤ #B :=
  csInf_le (OrderBot.bddBelow _) ⟨B, hopen, hbase, rfl⟩

/-- `localCharacter X x` is always at most `#(Set X)`. -/
theorem localCharacter_le_mk_set (x : X) : localCharacter X x ≤ #(Set X) := by
  have h := localCharacter_le_of_basis (B := {U : Set X | IsOpen U ∧ x ∈ U})
    (fun _ h ↦ h) (fun U hU hxU ↦ ⟨U, ⟨hU, hxU⟩, Subset.rfl⟩)
  exact h.trans (Cardinal.mk_set_le _)

/-- The character `χ(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def character (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u}) (⨆ x : X, localCharacter X x)

/-- Character is always at least `ℵ₀`. -/
theorem aleph0_le_character (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ character X :=
  le_max_left _ _

/-- Every point's local character is at most `character X`. -/
theorem localCharacter_le_character (x : X) : localCharacter X x ≤ character X := by
  have hbdd : BddAbove (range (localCharacter X)) :=
    ⟨#(Set X), by rintro _ ⟨y, rfl⟩; exact localCharacter_le_mk_set y⟩
  exact (le_ciSup hbdd x).trans (le_max_right _ _)

/-- Characterization of `character X ≤ κ` for an infinite cardinal `κ`. -/
theorem character_le_iff {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) ≤ κ) :
    character X ≤ κ ↔
      ∀ x : X, ∃ B : Set (Set X), (∀ b ∈ B, IsOpen b ∧ x ∈ b) ∧
        (∀ U, IsOpen U → x ∈ U → ∃ b ∈ B, b ⊆ U) ∧ #B ≤ κ := by
  constructor
  · intro h x
    obtain ⟨B, hopen, hbase, hcard⟩ := exists_nhds_basis_mk_eq_localCharacter x
    exact ⟨B, hopen, hbase, hcard.symm ▸ (localCharacter_le_character x).trans h⟩
  · intro h
    refine max_le hκ (ciSup_le' fun x ↦ ?_)
    obtain ⟨B, hopen, hbase, hcard⟩ := h x
    exact (localCharacter_le_of_basis hopen hbase).trans hcard

/-- `character X = ℵ₀` iff `X` is first countable. -/
theorem character_eq_aleph0_iff :
    character X = (ℵ₀ : Cardinal.{u}) ↔ FirstCountableTopology X := by
  rw [le_antisymm_iff, and_iff_left (aleph0_le_character X), character_le_iff le_rfl]
  constructor
  · intro h
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨B, hopen, hbase, hcard⟩ := h x
    have hcnt : B.Countable := Cardinal.le_aleph0_iff_set_countable.mp hcard
    have hhas : (𝓝 x).HasCountableBasis (fun b ↦ b ∈ B) id := by
      refine ⟨⟨fun U ↦ ?_⟩, hcnt⟩
      constructor
      · intro hU
        obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
        obtain ⟨b, hbB, hbV⟩ := hbase V hVopen hxV
        exact ⟨b, hbB, hbV.trans hVU⟩
      · rintro ⟨b, hbB, hbU⟩
        exact Filter.mem_of_superset ((hopen b hbB).1.mem_nhds (hopen b hbB).2) hbU
    exact hhas.isCountablyGenerated
  · intro h x
    obtain ⟨u, hu⟩ := Filter.exists_antitone_basis (𝓝 x)
    choose B hBu hBo hxB using fun n ↦ mem_nhds_iff.mp (hu.mem n)
    refine ⟨range B, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact ⟨hBo n, hxB n⟩
    · intro U hU hxU
      obtain ⟨n, hn⟩ := hu.mem_iff.mp (hU.mem_nhds hxU)
      exact ⟨B n, ⟨n, rfl⟩, (hBu n).trans hn⟩
    · exact Cardinal.le_aleph0_iff_set_countable.mpr (countable_range B)

/-- Local character is invariant under homeomorphism. -/
theorem localCharacter_homeomorph (e : X ≃ₜ Y) (x : X) :
    localCharacter X x = localCharacter Y (e x) := by
  have hle : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
      (f : A ≃ₜ B) (a : A), localCharacter A a ≤ localCharacter B (f a) := by
    intro A B _ _ f a
    obtain ⟨C, hopen, hbase, hcard⟩ := exists_nhds_basis_mk_eq_localCharacter (f a)
    rw [← hcard]
    refine (localCharacter_le_of_basis (B := (fun U ↦ f ⁻¹' U) '' C) ?_ ?_).trans
      Cardinal.mk_image_le
    · rintro _ ⟨U, hUC, rfl⟩
      exact ⟨(hopen U hUC).1.preimage f.continuous, (hopen U hUC).2⟩
    · intro U hU haU
      obtain ⟨V, hVC, hVsub⟩ := hbase (f.symm ⁻¹' U) (hU.preimage f.symm.continuous)
        (by simpa using haU)
      refine ⟨f ⁻¹' V, ⟨V, hVC, rfl⟩, fun z hz ↦ ?_⟩
      simpa using hVsub hz
  refine le_antisymm (hle e x) ?_
  have h := hle e.symm (e x)
  simpa using h

/-- Character is invariant under homeomorphism. -/
theorem character_homeomorph (e : X ≃ₜ Y) : character X = character Y := by
  simp only [character]
  congr 1
  have hbddX : BddAbove (range (localCharacter X)) :=
    ⟨#(Set X), by rintro _ ⟨x, rfl⟩; exact localCharacter_le_mk_set x⟩
  have hbddY : BddAbove (range (localCharacter Y)) :=
    ⟨#(Set Y), by rintro _ ⟨y, rfl⟩; exact localCharacter_le_mk_set y⟩
  refine le_antisymm (ciSup_le' fun x ↦ ?_) (ciSup_le' fun y ↦ ?_)
  · rw [localCharacter_homeomorph e x]
    exact le_ciSup hbddY (e x)
  · have h := localCharacter_homeomorph e (e.symm y)
    rw [e.apply_symm_apply] at h
    rw [← h]
    exact le_ciSup hbddX (e.symm y)

/-! ### Extended classical cardinal invariants -/

/-- A family `B` of nonempty open sets is a *`π`-base* for `X` if every nonempty open set
contains a member of `B`. -/
def IsPiBase (B : Set (Set X)) : Prop :=
  (∀ b ∈ B, IsOpen b ∧ b.Nonempty) ∧ ∀ U : Set X, IsOpen U → U.Nonempty → ∃ b ∈ B, b ⊆ U

/-- The `π`-weight `πw(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def piWeight (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u}) (sInf {κ : Cardinal.{u} | ∃ B : Set (Set X), IsPiBase B ∧ #B = κ})

/-- `π`-weight is always at least `ℵ₀`. -/
theorem aleph0_le_piWeight (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ piWeight X :=
  le_max_left _ _

private theorem piWeightSet_nonempty (X : Type u) [TopologicalSpace X] :
    {κ : Cardinal.{u} | ∃ B : Set (Set X), IsPiBase B ∧ #B = κ}.Nonempty :=
  ⟨#{U : Set X | IsOpen U ∧ U.Nonempty}, {U : Set X | IsOpen U ∧ U.Nonempty},
    ⟨fun _ h ↦ h, fun U hU hne ↦ ⟨U, ⟨hU, hne⟩, Subset.rfl⟩⟩, rfl⟩

/-- Every topological space has a `π`-base of cardinality at most `piWeight X`. -/
theorem exists_piBase_mk_le_piWeight (X : Type u) [TopologicalSpace X] :
    ∃ B : Set (Set X), IsPiBase B ∧ #B ≤ piWeight X := by
  obtain ⟨B, hB, hcard⟩ := csInf_mem (piWeightSet_nonempty X)
  exact ⟨B, hB, hcard.symm ▸ le_max_right _ _⟩

/-- Characterization of `piWeight X ≤ κ` for an infinite cardinal `κ`. -/
theorem piWeight_le_iff {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) ≤ κ) :
    piWeight X ≤ κ ↔ ∃ B : Set (Set X), IsPiBase B ∧ #B ≤ κ := by
  constructor
  · intro h
    obtain ⟨B, hB, hle⟩ := exists_piBase_mk_le_piWeight X
    exact ⟨B, hB, hle.trans h⟩
  · rintro ⟨B, hB, hle⟩
    exact max_le hκ ((csInf_le (OrderBot.bddBelow _) (⟨B, hB, rfl⟩ :
      #B ∈ {κ : Cardinal.{u} | ∃ B : Set (Set X), IsPiBase B ∧ #B = κ})).trans hle)

/-- A family `N` of subsets of `X` is a *network* for `X` if every open neighborhood of a point
contains a member of `N` containing that point. -/
def IsNetwork (N : Set (Set X)) : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ A ∈ N, x ∈ A ∧ A ⊆ U

/-- The network weight `nw(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def networkWeight (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u}) (sInf {κ : Cardinal.{u} | ∃ N : Set (Set X), IsNetwork N ∧ #N = κ})

/-- Network weight is always at least `ℵ₀`. -/
theorem aleph0_le_networkWeight (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ networkWeight X :=
  le_max_left _ _

private theorem networkWeightSet_nonempty (X : Type u) [TopologicalSpace X] :
    {κ : Cardinal.{u} | ∃ N : Set (Set X), IsNetwork N ∧ #N = κ}.Nonempty :=
  ⟨#{U : Set X | IsOpen U}, {U : Set X | IsOpen U},
    fun _ U hU hxU ↦ ⟨U, hU, hxU, Subset.rfl⟩, rfl⟩

/-- Every topological space has a network of cardinality at most `networkWeight X`. -/
theorem exists_network_mk_le_networkWeight (X : Type u) [TopologicalSpace X] :
    ∃ N : Set (Set X), IsNetwork N ∧ #N ≤ networkWeight X := by
  obtain ⟨N, hN, hcard⟩ := csInf_mem (networkWeightSet_nonempty X)
  exact ⟨N, hN, hcard.symm ▸ le_max_right _ _⟩

/-- Characterization of `networkWeight X ≤ κ` for an infinite cardinal `κ`. -/
theorem networkWeight_le_iff {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) ≤ κ) :
    networkWeight X ≤ κ ↔ ∃ N : Set (Set X), IsNetwork N ∧ #N ≤ κ := by
  constructor
  · intro h
    obtain ⟨N, hN, hle⟩ := exists_network_mk_le_networkWeight X
    exact ⟨N, hN, hle.trans h⟩
  · rintro ⟨N, hN, hle⟩
    exact max_le hκ ((csInf_le (OrderBot.bddBelow _) (⟨N, hN, rfl⟩ :
      #N ∈ {κ : Cardinal.{u} | ∃ N : Set (Set X), IsNetwork N ∧ #N = κ})).trans hle)

/-- The local `π`-character `πχ(x, X)` at a point `x : X`. -/
noncomputable def localPiCharacter (X : Type u) [TopologicalSpace X] (x : X) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ B : Set (Set X),
    (∀ b ∈ B, IsOpen b ∧ b.Nonempty) ∧ (∀ U, IsOpen U → x ∈ U → ∃ b ∈ B, b ⊆ U) ∧ #B = κ}

/-- The `π`-character `πχ(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def piCharacter (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u}) (⨆ x : X, localPiCharacter X x)

/-- `π`-character is always at least `ℵ₀`. -/
theorem aleph0_le_piCharacter (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ piCharacter X :=
  le_max_left _ _

/-- The local pseudocharacter `ψ(x, X)` at a point `x : X`: least cardinality of a family of
open sets whose intersection is `{x}` (meaningful on `T₁` spaces). -/
noncomputable def localPseudocharacter (X : Type u) [TopologicalSpace X] (x : X) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ ⋂₀ U = {x} ∧ #U = κ}

/-- The pseudocharacter `ψ(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def pseudocharacter (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u}) (⨆ x : X, localPseudocharacter X x)

/-- Pseudocharacter is always at least `ℵ₀`. -/
theorem aleph0_le_pseudocharacter (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ pseudocharacter X :=
  le_max_left _ _

/-- The tightness `t(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def tightness (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u})
    (sInf {κ : Cardinal.{u} | ∀ (A : Set X) (x : X), x ∈ closure A →
      ∃ B ⊆ A, #B ≤ κ ∧ x ∈ closure B})

/-- Tightness is always at least `ℵ₀`. -/
theorem aleph0_le_tightness (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ tightness X :=
  le_max_left _ _

private theorem tightnessSet_nonempty (X : Type u) [TopologicalSpace X] :
    {κ : Cardinal.{u} | ∀ (A : Set X) (x : X), x ∈ closure A →
      ∃ B ⊆ A, #B ≤ κ ∧ x ∈ closure B}.Nonempty :=
  ⟨#X, fun A _ hx ↦ ⟨A, Subset.rfl, Cardinal.mk_set_le A, hx⟩⟩

/-- Characterization of `tightness X ≤ κ` for an infinite cardinal `κ`. -/
theorem tightness_le_iff {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) ≤ κ) :
    tightness X ≤ κ ↔
      ∀ (A : Set X) (x : X), x ∈ closure A → ∃ B ⊆ A, #B ≤ κ ∧ x ∈ closure B := by
  constructor
  · intro h A x hx
    obtain ⟨B, hBA, hBcard, hxB⟩ := csInf_mem (tightnessSet_nonempty X) A x hx
    exact ⟨B, hBA, hBcard.trans ((le_max_right _ _).trans h), hxB⟩
  · intro h
    exact max_le hκ (csInf_le (OrderBot.bddBelow _) h)

/-- `tightness X = ℵ₀` iff `X` is countably tight. -/
theorem tightness_eq_aleph0_iff :
    tightness X = (ℵ₀ : Cardinal.{u}) ↔ TopologyByExample.CountablyTightSpace X := by
  rw [le_antisymm_iff, and_iff_left (aleph0_le_tightness X), tightness_le_iff le_rfl]
  constructor
  · intro h
    refine ⟨fun A x hx ↦ ?_⟩
    obtain ⟨B, hBA, hBcard, hxB⟩ := h A x hx
    exact ⟨B, hBA, Cardinal.le_aleph0_iff_set_countable.mp hBcard, hxB⟩
  · intro h A x hx
    obtain ⟨B, hBA, hBcnt, hxB⟩ := h.out A x hx
    exact ⟨B, hBA, Cardinal.le_aleph0_iff_set_countable.mpr hBcnt, hxB⟩

/-- The spread `s(X)` of a topological space: supremum of cardinalities of discrete subspaces,
floored at `ℵ₀`. -/
noncomputable def spread (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u})
    (sSup {κ : Cardinal.{u} | ∃ D : Set X, DiscreteTopology D ∧ #D = κ})

/-- Spread is always at least `ℵ₀`. -/
theorem aleph0_le_spread (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ spread X :=
  le_max_left _ _

/-- The extent `e(X)` of a topological space: supremum of cardinalities of closed discrete
subspaces, floored at `ℵ₀`. -/
noncomputable def extent (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u})
    (sSup {κ : Cardinal.{u} | ∃ D : Set X, IsClosed D ∧ DiscreteTopology D ∧ #D = κ})

/-- Extent is always at least `ℵ₀`. -/
theorem aleph0_le_extent (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ extent X :=
  le_max_left _ _

/-- The hereditary density `hd(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def hereditaryDensity (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u}) (⨆ Y : Set X, density Y)

/-- Hereditary density is always at least `ℵ₀`. -/
theorem aleph0_le_hereditaryDensity (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ hereditaryDensity X :=
  le_max_left _ _

/-- The hereditary Lindelöf degree `hL(X)` of a topological space, floored at `ℵ₀`. -/
noncomputable def hereditaryLindelof (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max (ℵ₀ : Cardinal.{u}) (⨆ Y : Set X, lindelofDegree Y)

/-- Hereditary Lindelöf degree is always at least `ℵ₀`. -/
theorem aleph0_le_hereditaryLindelof (X : Type u) [TopologicalSpace X] :
    (ℵ₀ : Cardinal.{u}) ≤ hereditaryLindelof X :=
  le_max_left _ _

/-- `hereditaryDensity X = ℵ₀` iff every subspace of `X` is separable. -/
theorem hereditaryDensity_eq_aleph0_iff :
    hereditaryDensity X = (ℵ₀ : Cardinal.{u}) ↔ ∀ Y : Set X, SeparableSpace Y := by
  rw [le_antisymm_iff, and_iff_left (aleph0_le_hereditaryDensity X)]
  simp only [hereditaryDensity, max_le_iff, le_rfl, true_and]
  constructor
  · intro h Y
    rw [← density_eq_aleph0_iff]
    refine le_antisymm ?_ (aleph0_le_density Y)
    have hbdd : BddAbove (range fun Z : Set X ↦ density Z) := by
      refine ⟨max (ℵ₀ : Cardinal.{u}) #X, ?_⟩
      rintro _ ⟨Z, rfl⟩
      exact (density_le_of_dense dense_univ).trans
        (max_le_max_left _ ((Cardinal.mk_univ.symm ▸ Cardinal.mk_set_le Z)))
    exact (le_ciSup hbdd Y).trans h
  · intro h
    refine ciSup_le' fun Y ↦ ?_
    exact (density_eq_aleph0_iff.mpr (h Y)).le

/-- `hereditaryLindelof X = ℵ₀` iff every subspace of `X` is Lindelöf. -/
theorem hereditaryLindelof_eq_aleph0_iff :
    hereditaryLindelof X = (ℵ₀ : Cardinal.{u}) ↔ ∀ Y : Set X, LindelofSpace Y := by
  rw [le_antisymm_iff, and_iff_left (aleph0_le_hereditaryLindelof X)]
  simp only [hereditaryLindelof, max_le_iff, le_rfl, true_and]
  constructor
  · intro h Y
    rw [← lindelofDegree_eq_aleph0_iff]
    refine le_antisymm ?_ (aleph0_le_lindelofDegree Y)
    have hbdd : BddAbove (range fun Z : Set X ↦ lindelofDegree Z) := by
      refine ⟨max (ℵ₀ : Cardinal.{u}) #(Set X), ?_⟩
      rintro _ ⟨Z, rfl⟩
      rw [lindelofDegree_le_iff (le_max_left _ _)]
      intro U _ hcov
      have hZU : #U ≤ #(Set Z) := Cardinal.mk_set_le U
      have hSZ : #(Set Z) ≤ #(Set X) := by
        refine Cardinal.mk_le_of_injective (f := fun A : Set Z ↦ Subtype.val '' A) ?_
        intro A₁ A₂ hA
        exact Subtype.val_injective.image_injective hA
      exact ⟨U, Subset.rfl, (hZU.trans hSZ).trans (le_max_right _ _), hcov⟩
    exact (le_ciSup hbdd Y).trans h
  · intro h
    refine ciSup_le' fun Y ↦ ?_
    exact (lindelofDegree_eq_aleph0_iff.mpr (h Y)).le

end TopologyByExample.Cardinals
