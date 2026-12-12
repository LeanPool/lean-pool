/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcConnectedExamples
public import LeanPool.TopologyByExample.Theorems.Category
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Eventually-zero real sequences

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/
@[expose] public section
open Set Topology TopologicalSpace
namespace TopologyByExample

/-- The linear subspace of eventually-zero real sequences. -/
def finiteSupportSequences : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | ∃ N, ∀ n, N ≤ n → f n = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun n hn ↦ by simp [hN n (le_trans (le_max_left _ _) hn),
      hM n (le_trans (le_max_right _ _) hn)]⟩
  smul_mem' := by
    rintro a f ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩

/-- Eventually-zero sequences with the topology induced from the countable product. -/
abbrev FiniteSupportSequences := finiteSupportSequences

namespace FiniteSupportSequences

/-- Sequences supported strictly below a fixed index. -/
def initialSupport (N : ℕ) : Submodule ℝ FiniteSupportSequences where
  carrier := {f | ∀ n, N ≤ n → (f : ℕ → ℝ) n = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg n hn; simp [hf n hn, hg n hn]
  smul_mem' := by intro a f hf n hn; simp [hf n hn]

/-- A sequence with one nonzero coordinate. -/
def unitSequence (N : ℕ) : FiniteSupportSequences :=
  ⟨fun n ↦ if n = N then 1 else 0, ⟨N + 1, fun n hn ↦ by
    have : n ≠ N := by omega
    simp [this]⟩⟩

/-- Bounded initial supports form closed subspaces. -/
theorem isClosed_initialSupport (N : ℕ) :
    IsClosed (initialSupport N : Set FiniteSupportSequences) := by
  have he : (initialSupport N : Set FiniteSupportSequences) =
      ⋂ n, ⋂ (_ : N ≤ n), {f : FiniteSupportSequences | (f : ℕ → ℝ) n = 0} := by
    ext f
    simp [initialSupport]
  rw [he]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply n).comp continuous_subtype_val) continuous_const

/-- No fixed initial segment supports every eventually-zero sequence. -/
theorem initialSupport_ne_top (N : ℕ) : initialSupport N ≠ ⊤ := by
  intro h
  have hx : unitSequence N ∈ initialSupport N := h ▸ Submodule.mem_top
  have he := hx N le_rfl
  simp [unitSequence] at he

/-- Each bounded-support subspace is nowhere dense. -/
theorem nowhereDense_initialSupport (N : ℕ) :
    IsNowhereDense (initialSupport N : Set FiniteSupportSequences) := by
  apply (isClosed_initialSupport N).isNowhereDense_iff.mpr
  by_contra h
  exact initialSupport_ne_top N ((initialSupport N).eq_top_of_nonempty_interior'
    (Set.nonempty_iff_ne_empty.mpr h))

/-- The whole sequence space is meagre in itself. -/
theorem isMeagre_univ : IsMeagre (univ : Set FiniteSupportSequences) := by
  have he : (⋃ N, (initialSupport N : Set FiniteSupportSequences)) = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨N, hN⟩ := f.property
    exact mem_iUnion.mpr ⟨N, hN⟩
  rw [← he]
  exact isMeagre_iUnion fun N ↦ (nowhereDense_initialSupport N).isMeagre

/-- The sequence space is not of second category. -/
theorem not_secondCategory : ¬¬IsMeagre (univ : Set FiniteSupportSequences) :=
  fun h ↦ h isMeagre_univ

/-- This sequence space is not a Baire space. -/
theorem not_baireSpace : ¬BaireSpace FiniteSupportSequences := by
  intro h
  exact not_isMeagre_of_isOpen isOpen_univ (Set.univ_nonempty) isMeagre_univ

/-- Straight segments give injective paths between distinct sequences. -/
theorem arcConnectedSpace : ArcConnectedSpace FiniteSupportSequences :=
  arcConnectedSpace_of_real_vector_space

/-- The inherited countable-product topology is metrizable. -/
theorem metrizableSpace : MetrizableSpace FiniteSupportSequences :=
  (IsEmbedding.subtypeVal :
    IsEmbedding (fun f : FiniteSupportSequences ↦ (f : ℕ → ℝ))).metrizableSpace

/-- A countable base restricts from the ambient countable product. -/
theorem secondCountableTopology : SecondCountableTopology FiniteSupportSequences :=
  (IsEmbedding.subtypeVal :
    IsEmbedding (fun f : FiniteSupportSequences ↦ (f : ℕ → ℝ))).secondCountableTopology

/-- Extend a finite tuple by zero. -/
def fromInitial (N : ℕ) (f : Fin N → ℝ) : FiniteSupportSequences :=
  ⟨fun n ↦ if h : n < N then f ⟨n, h⟩ else 0,
    ⟨N, fun n hn ↦ by simp [not_lt.mpr hn]⟩⟩

/-- Extending finite tuples by zero is continuous. -/
theorem continuous_fromInitial (N : ℕ) : Continuous (fromInitial N) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  by_cases h : n < N
  · simpa [fromInitial, h] using (continuous_apply (⟨n, h⟩ : Fin N))
  · simpa [fromInitial, h] using (continuous_const : Continuous (fun _ : Fin N → ℝ ↦ (0 : ℝ)))

/-- The finite-dimensional subspaces give a countable σ-compact cover. -/
theorem sigmaCompactSpace : SigmaCompactSpace FiniteSupportSequences := by
  apply isSigmaCompact_univ_iff.mp
  have he : (⋃ N, range (fromInitial N)) = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨N, hN⟩ := f.property
    refine mem_iUnion.mpr ⟨N, (fun n ↦ (f : ℕ → ℝ) n), ?_⟩
    apply Subtype.ext
    funext n
    by_cases h : n < N
    · simp [fromInitial, h]
    · simp [fromInitial, h, hN n (Nat.le_of_not_lt h)]
  rw [← he]
  exact isSigmaCompact_iUnion _ fun N ↦ isSigmaCompact_range (continuous_fromInitial N)

/-- Convex neighbourhoods supply local arcs. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace FiniteSupportSequences := by
  refine ⟨fun x U hU hx ↦ ?_⟩
  obtain ⟨V, ⟨hV, hconv⟩, hsub⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x).mem_iff.mp (hU.mem_nhds hx)
  exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV,
    interior_subset.trans hsub, arcConnectedSpace_of_convex hconv.interior⟩

/-- No complete metric induces this topology. -/
theorem not_isCompletelyMetrizableSpace : ¬IsCompletelyMetrizableSpace FiniteSupportSequences :=
  fun _ ↦ not_baireSpace baireSpace_of_isCompletelyMetrizableSpace

/-- The zero sequence and a unit sequence are distinct. -/
instance : Nontrivial FiniteSupportSequences := by
  refine ⟨⟨0, unitSequence 0, ?_⟩⟩
  intro h
  have := congrArg (fun f : FiniteSupportSequences ↦ (f : ℕ → ℝ) 0) h
  simp [unitSequence] at this

end FiniteSupportSequences
end TopologyByExample
