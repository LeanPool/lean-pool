/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendriteFiniteBoundaries

/-!
# Infinite puncture components force unbounded boundary sizes

Each of finitely many chosen components forces a different boundary point
in every sufficiently small neighborhood.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [TopologicalSpace X] [T1Space X]
variable [LocallyConnectedSpace X] [PreconnectedSpace X]

/-- Infinitely many puncture components rule out every uniform finite bound
on neighborhood boundaries. -/
theorem infinite_components_unbounded_boundaries (c : X)
    [Infinite (ConnectedComponents ({c}ᶜ : Set X))] (n : ℕ) :
    ∃ U : Set X, IsOpen U ∧ c ∈ U ∧
      ∀ V : Set X, IsOpen V → c ∈ V → V ⊆ U → Nonempty (Fin (n + 1) ↪ frontier V) := by
  classical
  let e := Infinite.natEmbedding (ConnectedComponents ({c}ᶜ : Set X))
  choose x hx using fun i : Fin (n + 1) ↦ ConnectedComponents.surjective_coe (e i.val)
  let U : Set X := (range (fun i ↦ (x i).val))ᶜ
  have hUo : IsOpen U := (finite_range (fun i ↦ (x i).val)).isClosed.isOpen_compl
  have hcU : c ∈ U := by
    rintro ⟨i, hi⟩
    exact (x i).property (mem_singleton_iff.mpr hi)
  refine ⟨U, hUo, hcU, ?_⟩
  intro V hVo hcV hVU
  let C (i : Fin (n + 1)) := connectedComponentIn ({c}ᶜ : Set X) (x i).val
  have hpoint (i : Fin (n + 1)) : ∃ y ∈ C i, y ∈ frontier V := by
    have hCc : IsConnected (C i) := isConnected_connectedComponentIn_iff.mpr (x i).property
    let : ConnectedSpace (C i) := isConnected_iff_connectedSpace.mp hCc
    let S : Set (C i) := (Subtype.val : C i → X) ⁻¹' V
    have hSne : S.Nonempty := by
      obtain ⟨y, hyV, hyC⟩ := mem_closure_iff.mp (puncture_mem_closure_component c (x i))
        V hVo hcV
      exact ⟨⟨y, hyC⟩, hyV⟩
    have hSproper : S ≠ univ := by
      intro he
      have hyS : (⟨(x i).val, mem_connectedComponentIn (x i).property⟩ : C i) ∈ S :=
        he.symm ▸ mem_univ _
      exact hVU hyS (mem_range_self i)
    obtain ⟨y, hy⟩ := nonempty_frontier_iff.mpr ⟨hSne, hSproper⟩
    exact ⟨y.val, y.property, continuous_subtype_val.frontier_preimage_subset V hy⟩
  choose y hyC hyV using hpoint
  have hyc (i : Fin (n + 1)) : y i ∈ ({c}ᶜ : Set X) :=
    connectedComponentIn_subset ({c}ᶜ : Set X) (x i).val (hyC i)
  have hcomp (i : Fin (n + 1)) : ConnectedComponents.mk ⟨y i, hyc i⟩ = e i.val := by
    have hi := hyC i
    change y i ∈ connectedComponentIn ({c}ᶜ : Set X) (x i).val at hi
    rw [connectedComponentIn_eq_image (x i).property] at hi
    obtain ⟨z, hz, hzy⟩ := hi
    have he : (⟨y i, hyc i⟩ : ({c}ᶜ : Set X)) = z := Subtype.ext hzy.symm
    rw [he]
    exact (ConnectedComponents.coe_eq_coe'.mpr hz).trans (hx i)
  refine ⟨⟨fun i ↦ ⟨y i, hyV i⟩, ?_⟩⟩
  intro i j he
  apply Fin.ext
  apply e.injective
  rw [← hcomp i, ← hcomp j]
  have heval : y i = y j := congrArg (fun z : frontier V ↦ z.val) he
  exact congrArg ConnectedComponents.mk (Subtype.ext heval)

end TopologyByExample.DendriteTheory
