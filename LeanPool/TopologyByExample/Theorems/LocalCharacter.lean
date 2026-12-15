/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Bases

/-!
# Local bases and character

Character is the raw minimum size of a local base: it is one at an isolated
point, without inflation to an infinite cardinal.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology Cardinal

namespace TopologyByExample.CardinalFunctions

universe u
variable {X : Type u} [TopologicalSpace X] {x : X} {B : Set (Set X)}

/-- A local base consists of neighbourhoods and refines every neighbourhood. -/
structure IsLocalBase (x : X) (B : Set (Set X)) : Prop where
  /-- Each member is a neighbourhood of the given point. -/
  mem_nhds : ∀ U ∈ B, U ∈ 𝓝 x
  /-- Every neighbourhood contains a member of the family. -/
  cofinal : ∀ U ∈ 𝓝 x, ∃ V ∈ B, V ⊆ U

/-- A local base is nonempty, including at an isolated point. -/
theorem IsLocalBase.nonempty (hB : IsLocalBase x B) : B.Nonempty := by
  obtain ⟨V, hV, _⟩ := hB.cofinal univ univ_mem
  exact ⟨V, hV⟩

/-- The local-base definition agrees with the filter-basis interface. -/
theorem isLocalBase_iff_hasBasis :
    IsLocalBase x B ↔ (𝓝 x).HasBasis (· ∈ B) id := by
  constructor
  · intro h
    exact ⟨fun U => ⟨h.cofinal U, fun ⟨V, hV, hVU⟩ => mem_of_superset (h.mem_nhds V hV) hVU⟩⟩
  · intro h
    exact ⟨fun U hU => h.mem_of_mem hU, fun U hU => h.mem_iff.mp hU⟩

/-- All neighbourhoods form a local base. -/
theorem isLocalBase_nhds (x : X) : IsLocalBase x {U | U ∈ 𝓝 x} :=
  ⟨fun _ h => h, fun U hU => ⟨U, hU, Subset.rfl⟩⟩

/-- The least cardinality of a local base at a point. -/
noncomputable def localCharacter (x : X) : Cardinal.{u} :=
  sInf {κ | ∃ B : Set (Set X), IsLocalBase x B ∧ #B = κ}

/-- A local base attains the minimum defining local character. -/
theorem exists_localBase_cardinal_eq (x : X) :
    ∃ B : Set (Set X), IsLocalBase x B ∧ #B = localCharacter x := by
  have hne : {κ : Cardinal.{u} | ∃ B : Set (Set X), IsLocalBase x B ∧ #B = κ}.Nonempty :=
    ⟨_, _, isLocalBase_nhds x, rfl⟩
  exact csInf_mem hne

/-- Any local base bounds the local character. -/
theorem IsLocalBase.localCharacter_le (hB : IsLocalBase x B) : localCharacter x ≤ #B :=
  csInf_le' ⟨B, hB, rfl⟩

/-- A character bound is equivalent to the existence of a base of that size or smaller. -/
theorem localCharacter_le_iff {κ : Cardinal.{u}} :
    localCharacter x ≤ κ ↔ ∃ B : Set (Set X), IsLocalBase x B ∧ #B ≤ κ := by
  constructor
  · intro h
    obtain ⟨B, hB, hcard⟩ := exists_localBase_cardinal_eq x
    exact ⟨B, hB, hcard.trans_le h⟩
  · rintro ⟨B, hB, hcard⟩
    exact hB.localCharacter_le.trans hcard

/-- Local character is positive at every point. -/
theorem one_le_localCharacter (x : X) : 1 ≤ localCharacter x := by
  obtain ⟨B, hB, hcard⟩ := exists_localBase_cardinal_eq x
  rw [← hcard]
  have : Nonempty B := hB.nonempty.to_subtype
  exact Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr ‹Nonempty B›)

/-- Replacing each base member by an open neighbourhood does not increase its size. -/
theorem IsLocalBase.exists_open (hB : IsLocalBase x B) :
    ∃ C : Set (Set X), IsLocalBase x C ∧ (∀ U ∈ C, IsOpen U) ∧ #C ≤ #B := by
  classical
  have hex : ∀ U : B, ∃ V : Set X, V ⊆ U.val ∧ IsOpen V ∧ x ∈ V :=
    fun U => mem_nhds_iff.mp (hB.mem_nhds U U.property)
  choose V hsub hopen hmem using hex
  refine ⟨range V, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro U ⟨i, rfl⟩
    exact (hopen i).mem_nhds (hmem i)
  · intro U hU
    obtain ⟨W, hW, hWU⟩ := hB.cofinal U hU
    exact ⟨V ⟨W, hW⟩, mem_range_self _, (hsub _).trans hWU⟩
  · rintro U ⟨i, rfl⟩
    exact hopen i
  · exact mk_range_le

/-- Character can equivalently be computed using open local bases. -/
theorem exists_open_localBase_cardinal_eq (x : X) :
    ∃ B : Set (Set X), IsLocalBase x B ∧ (∀ U ∈ B, IsOpen U) ∧
      #B = localCharacter x := by
  obtain ⟨B, hB, hcard⟩ := exists_localBase_cardinal_eq x
  obtain ⟨C, hC, hCo, hCB⟩ := hB.exists_open
  exact ⟨C, hC, hCo, le_antisymm (hCB.trans_eq hcard) hC.localCharacter_le⟩

/-- An isolated point has character exactly one. -/
theorem localCharacter_eq_one_of_isOpen_singleton (hx : IsOpen ({x} : Set X)) :
    localCharacter x = 1 := by
  apply le_antisymm _ (one_le_localCharacter x)
  have hB : IsLocalBase x {({x} : Set X)} := by
    refine ⟨?_, ?_⟩
    · rintro U (rfl : U = {x})
      exact hx.mem_nhds (mem_singleton x)
    · intro U hU
      exact ⟨{x}, rfl, singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩
  simpa using hB.localCharacter_le

/-- First countability bounds raw local character by aleph-zero. -/
theorem localCharacter_le_aleph0 [FirstCountableTopology X] (x : X) :
    localCharacter x ≤ ℵ₀ := by
  obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
  have hB : IsLocalBase x (range V) := by
    refine ⟨?_, ?_⟩
    · rintro U ⟨n, rfl⟩
      exact hV.toHasBasis.mem_of_mem trivial
    · intro U hU
      obtain ⟨n, -, hn⟩ := hV.toHasBasis.mem_iff.mp hU
      exact ⟨V n, mem_range_self _, hn⟩
  have : Countable (range V) := (countable_range V).to_subtype
  exact hB.localCharacter_le.trans mk_le_aleph0

/-- The character of a space is the supremum of its local characters. -/
noncomputable def character (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ x : X, localCharacter x

/-- Every local character is bounded by the character of the whole space. -/
theorem localCharacter_le_character (x : X) : localCharacter x ≤ character X := by
  apply le_ciSup
  exact ⟨Cardinal.sum (fun x : X => localCharacter x), by
    rintro _ ⟨y, rfl⟩
    exact le_sum _ y⟩

/-- A uniform bound on local character bounds the character of the space. -/
theorem character_le_iff {κ : Cardinal.{u}} :
    character X ≤ κ ↔ ∀ x : X, localCharacter x ≤ κ := by
  exact ⟨fun h x => (localCharacter_le_character x).trans h, fun h => ciSup_le' h⟩

/-- A nonempty space has positive character. -/
theorem one_le_character [Nonempty X] : 1 ≤ character X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (one_le_localCharacter x).trans (localCharacter_le_character x)

/-- First countability bounds the character of a space by aleph-zero. -/
theorem character_le_aleph0 [FirstCountableTopology X] : character X ≤ ℵ₀ :=
  character_le_iff.mpr localCharacter_le_aleph0

end TopologyByExample.CardinalFunctions
