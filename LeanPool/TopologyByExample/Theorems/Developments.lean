/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteOpenRefinements
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Developments and discrete closed refinements

A development is a sequence of open covers whose point stars refine every
neighbourhood. A well ordering of any open cover assigns each point to its
first member. The closed points whose development stars lie in that member
form a discrete closed family at each stage; all stages together cover the space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

namespace TopologyByExample

/-- A sequence of open covers whose point stars refine every neighbourhood. -/
structure Development (X : Type*) [TopologicalSpace X] where
  /-- The open cover at each stage. -/
  cover : ℕ → Set (Set X)
  /-- Every cover member is open. -/
  isOpen : ∀ n U, U ∈ cover n → IsOpen U
  /-- Every stage covers the whole space. -/
  sUnion_eq : ∀ n, ⋃₀ cover n = univ
  /-- At some stage, every cover member containing a point lies in its chosen neighbourhood. -/
  refines : ∀ x U, IsOpen U → x ∈ U → ∃ n, ∀ V ∈ cover n, x ∈ V → V ⊆ U

namespace Development

variable {X : Type*} [TopologicalSpace X] (D : Development X)

/-- A stage of the development covers each point. -/
theorem exists_mem (n : ℕ) (x : X) : ∃ V ∈ D.cover n, x ∈ V :=
  mem_sUnion.1 (D.sUnion_eq n ▸ mem_univ x)

section OrderedCover

variable {ι : Type*} [LinearOrder ι] (U : ι → Set X)

/-- The points first lying in a cover member and having their entire development star inside it. -/
def closedCell (n : ℕ) (i : ι) : Set X :=
  (⋃ j ∈ Iio i, U j)ᶜ ∩ (⋃₀ {V ∈ D.cover n | ¬V ⊆ U i})ᶜ

/-- Membership records both the first-cover and the star conditions. -/
theorem mem_closedCell_iff {n : ℕ} {i : ι} {x : X} :
    x ∈ D.closedCell U n i ↔
      (∀ j < i, x ∉ U j) ∧ ∀ V ∈ D.cover n, x ∈ V → V ⊆ U i := by
  simp only [closedCell, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_Iio, mem_sUnion,
    mem_sep_iff, not_exists, not_and]
  constructor
  · rintro ⟨hfirst, hstar⟩
    exact ⟨hfirst, fun V hV hxV ↦ by_contra fun hsub ↦ hstar V ⟨hV, hsub⟩ hxV⟩
  · rintro ⟨hfirst, hstar⟩
    exact ⟨hfirst, fun V hV hxV ↦ hV.2 (hstar V hV.1 hxV)⟩

/-- Each cell is closed. -/
theorem isClosed_closedCell (hUo : ∀ i, IsOpen (U i)) (n : ℕ) (i : ι) :
    IsClosed (D.closedCell U n i) :=
  (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hUo j).isClosed_compl.inter
    (isOpen_sUnion (s := {V ∈ D.cover n | ¬V ⊆ U i})
      fun V hV ↦ D.isOpen n V hV.1).isClosed_compl

/-- Each closed cell lies in its assigned cover member. -/
theorem closedCell_subset (n : ℕ) (i : ι) : D.closedCell U n i ⊆ U i := by
  intro x hx
  obtain ⟨V, hV, hxV⟩ := D.exists_mem n x
  exact (D.mem_closedCell_iff U).1 hx |>.2 V hV hxV hxV

/-- Each development stage produces a discrete family of closed cells. -/
theorem isDiscreteFamily_closedCell (n : ℕ) : IsDiscreteFamily (D.closedCell U n) := by
  intro x
  obtain ⟨V, hV, hxV⟩ := D.exists_mem n x
  refine ⟨V, D.isOpen n V hV, hxV, ?_⟩
  rintro i j ⟨y, hyV, hyi⟩ ⟨z, hzV, hzj⟩
  have hi := (D.mem_closedCell_iff U).1 hyi
  have hj := (D.mem_closedCell_iff U).1 hzj
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim (hj.1 i hij (hi.2 V hV hyV hzV))
  · exact hij
  · exact False.elim (hi.1 j hji (hj.2 V hV hzV hyV))

variable [WellFoundedLT ι]

/-- All closed stages together cover the space. -/
theorem iUnion_closedCell (hUo : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    (⋃ n, ⋃ i, D.closedCell U n i) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i, hxi, hfirst⟩ := wellFounded_lt.has_min {i | x ∈ U i} (hcover x)
  obtain ⟨n, hn⟩ := D.refines x (U i) (hUo i) hxi
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, (D.mem_closedCell_iff U).2 ?_⟩⟩
  exact ⟨fun j hji hxj ↦ hfirst j hxj hji, hn⟩

end OrderedCover

include D

/-- Every open cover has a countable union of discrete closed families refining it. -/
theorem exists_discrete_closed_refinement {ι : Type*} (U : ι → Set X)
    (hUo : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ F : ℕ → ι → Set X, (∀ n i, IsClosed (F n i)) ∧
      (∀ n, IsDiscreteFamily (F n)) ∧ (∀ n i, F n i ⊆ U i) ∧
      (⋃ n, ⋃ i, F n i) = univ := by
  obtain ⟨horder, hwf⟩ := exists_wellFoundedLT ι
  let := horder
  let := hwf
  exact ⟨D.closedCell U, D.isClosed_closedCell U hUo,
    D.isDiscreteFamily_closedCell U, D.closedCell_subset U, D.iUnion_closedCell U hUo hcover⟩

/-- In a collectionwise-normal space, development refinements can be chosen open and discrete. -/
theorem exists_discrete_open_refinement [CollectionwiseNormalSpace X]
    {ι : Type*} (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ V : ℕ → ι → Set X, (∀ n i, IsOpen (V n i)) ∧
      (∀ n, IsDiscreteFamily (V n)) ∧ (∀ n i, V n i ⊆ U i) ∧
      (⋃ n, ⋃ i, V n i) = univ := by
  obtain ⟨F, hFc, hFd, hFU, hFcover⟩ := D.exists_discrete_closed_refinement U hUo hcover
  choose V hVo hFV hVU hVd using fun n ↦
    CollectionwiseNormalSpace.discrete_open_expansion (F n) U (hFc n) (hFd n) hUo (hFU n)
  refine ⟨V, hVo, hVd, hVU, ?_⟩
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, i, hx⟩ := mem_iUnion₂.1 (hFcover ▸ mem_univ x)
  exact mem_iUnion₂.2 ⟨n, i, hFV n i hx⟩

end Development
end TopologyByExample
