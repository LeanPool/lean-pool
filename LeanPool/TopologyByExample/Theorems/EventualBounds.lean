/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Eventual bounds and the bounding and dominating numbers

The bounding and dominating numbers are minima over actual families of
functions on the naturals. Countable families have a diagonal eventual
bound. The minima are attained, and their small-family interfaces do not
assume any cardinal-characteristic equality.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Cardinal

namespace TopologyByExample.CardinalCharacteristics

/-- A family of natural-valued functions has a common eventual upper bound. -/
def IsEventuallyBounded (F : Set (ℕ → ℕ)) : Prop :=
  ∃ g : ℕ → ℕ, ∀ f ∈ F, f ≤ᶠ[atTop] g

/-- A family is unbounded in the eventual domination order. -/
def IsUnbounded (F : Set (ℕ → ℕ)) : Prop := ¬IsEventuallyBounded F

/-- Every natural-valued function is eventually dominated by a family member. -/
def IsDominating (F : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ F, g ≤ᶠ[atTop] f

/-- Eventual boundedness passes to subfamilies. -/
theorem IsEventuallyBounded.mono {F G : Set (ℕ → ℕ)} (hG : IsEventuallyBounded G)
    (hFG : F ⊆ G) : IsEventuallyBounded F := by
  obtain ⟨g, hg⟩ := hG
  exact ⟨g, fun f hf ↦ hg f (hFG hf)⟩

/-- A diagonal maximum eventually bounds each row of a sequence. -/
theorem exists_bound_sequence (f : ℕ → ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ i, f i ≤ᶠ[atTop] g := by
  classical
  refine ⟨fun n ↦ (Finset.range (n + 1)).sup (fun i ↦ f i n), ?_⟩
  intro i
  filter_upwards [eventually_ge_atTop i] with n hn
  exact Finset.le_sup (f := fun j ↦ f j n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- Every countable family is eventually bounded. -/
theorem isEventuallyBounded_of_countable {F : Set (ℕ → ℕ)} (hF : F.Countable) :
    IsEventuallyBounded F := by
  classical
  by_cases hne : F.Nonempty
  · let : Countable F := hF.to_subtype
    let : Nonempty F := hne.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat F
    obtain ⟨g, hg⟩ := exists_bound_sequence (fun n ↦ (e n).val)
    refine ⟨g, ?_⟩
    intro f hf
    obtain ⟨n, hn⟩ := he ⟨f, hf⟩
    simpa only [hn] using hg n
  · refine ⟨fun _ ↦ 0, ?_⟩
    intro f hf
    exact (hne ⟨f, hf⟩).elim

/-- No function eventually dominates every function. -/
theorem isUnbounded_univ : IsUnbounded (univ : Set (ℕ → ℕ)) := by
  rintro ⟨g, hg⟩
  have h := hg (fun n ↦ g n + 1) (mem_univ _)
  obtain ⟨n, hn⟩ := h.exists
  exact Nat.not_succ_le_self _ hn

/-- The entire function space is dominating. -/
theorem isDominating_univ : IsDominating (univ : Set (ℕ → ℕ)) :=
  fun g ↦ ⟨g, mem_univ _, Eventually.of_forall (fun _ ↦ le_rfl)⟩

/-- Every dominating family is unbounded. -/
theorem IsDominating.isUnbounded {F : Set (ℕ → ℕ)} (hF : IsDominating F) :
    IsUnbounded F := by
  rintro ⟨g, hg⟩
  obtain ⟨f, hf, hgf⟩ := hF (fun n ↦ g n + 1)
  have hbad : ∀ᶠ n in atTop, g n + 1 ≤ g n := hgf.trans (hg f hf)
  obtain ⟨n, hn⟩ := hbad.exists
  exact Nat.not_succ_le_self _ hn

/-- The bounding number is the least cardinality of an unbounded family. -/
def boundingNumber : Cardinal := sInf {κ | ∃ F : Set (ℕ → ℕ), IsUnbounded F ∧ #F = κ}

/-- The dominating number is the least cardinality of a dominating family. -/
def dominatingNumber : Cardinal := sInf {κ | ∃ F : Set (ℕ → ℕ), IsDominating F ∧ #F = κ}

/-- The minimum defining the bounding number is attained. -/
theorem exists_unbounded_cardinal_eq :
    ∃ F : Set (ℕ → ℕ), IsUnbounded F ∧ #F = boundingNumber :=
  by
    change boundingNumber ∈ {κ | ∃ F : Set (ℕ → ℕ), IsUnbounded F ∧ #F = κ}
    exact csInf_mem ⟨_, univ, isUnbounded_univ, rfl⟩

/-- The minimum defining the dominating number is attained. -/
theorem exists_dominating_cardinal_eq :
    ∃ F : Set (ℕ → ℕ), IsDominating F ∧ #F = dominatingNumber :=
  by
    change dominatingNumber ∈ {κ | ∃ F : Set (ℕ → ℕ), IsDominating F ∧ #F = κ}
    exact csInf_mem ⟨_, univ, isDominating_univ, rfl⟩

/-- Every unbounded family has at least the bounding number of members. -/
theorem IsUnbounded.boundingNumber_le {F : Set (ℕ → ℕ)} (hF : IsUnbounded F) :
    boundingNumber ≤ #F := csInf_le' ⟨F, hF, rfl⟩

/-- Every dominating family has at least the dominating number of members. -/
theorem IsDominating.dominatingNumber_le {F : Set (ℕ → ℕ)} (hF : IsDominating F) :
    dominatingNumber ≤ #F := csInf_le' ⟨F, hF, rfl⟩

/-- Every family of size less than the bounding number has an eventual bound. -/
theorem isEventuallyBounded_of_cardinal_lt {F : Set (ℕ → ℕ)} (hF : #F < boundingNumber) :
    IsEventuallyBounded F := by
  by_contra h
  exact hF.not_ge (IsUnbounded.boundingNumber_le h)

/-- A family smaller than the dominating number misses an eventual domination target. -/
theorem exists_not_dominated_of_cardinal_lt {F : Set (ℕ → ℕ)}
    (hF : #F < dominatingNumber) : ∃ g : ℕ → ℕ, ∀ f ∈ F, ¬g ≤ᶠ[atTop] f := by
  by_contra! h
  exact hF.not_ge (IsDominating.dominatingNumber_le h)

/-- The bounding number is uncountable. -/
theorem aleph0_lt_boundingNumber : ℵ₀ < boundingNumber := by
  obtain ⟨F, hF, hc⟩ := exists_unbounded_cardinal_eq
  rw [← hc]
  by_contra! h
  exact hF (isEventuallyBounded_of_countable (le_aleph0_iff_set_countable.mp h))

/-- The bounding number is at least aleph one. -/
theorem aleph_one_le_boundingNumber : aleph 1 ≤ boundingNumber := by
  rw [← succ_aleph0]
  exact Order.succ_le_of_lt aleph0_lt_boundingNumber

/-- The bounding number does not exceed the dominating number. -/
theorem boundingNumber_le_dominatingNumber : boundingNumber ≤ dominatingNumber := by
  obtain ⟨F, hF, hc⟩ := exists_dominating_cardinal_eq
  exact hc ▸ hF.isUnbounded.boundingNumber_le

/-- The dominating number does not exceed the continuum. -/
theorem dominatingNumber_le_continuum : dominatingNumber ≤ continuum := by
  have h := isDominating_univ.dominatingNumber_le
  simpa using h

/-- The bounding number does not exceed the continuum. -/
theorem boundingNumber_le_continuum : boundingNumber ≤ continuum :=
  boundingNumber_le_dominatingNumber.trans dominatingNumber_le_continuum

/-- CH identifies both eventual-domination cardinals with the continuum. -/
theorem bounding_dominating_eq_of_ch (hCH : continuum.{0} = aleph 1) :
    boundingNumber = continuum ∧ dominatingNumber = continuum := by
  have hb : continuum ≤ boundingNumber := by
    rw [hCH]
    exact aleph_one_le_boundingNumber
  exact ⟨boundingNumber_le_continuum.antisymm hb,
    dominatingNumber_le_continuum.antisymm (hb.trans boundingNumber_le_dominatingNumber)⟩

end TopologyByExample.CardinalCharacteristics
