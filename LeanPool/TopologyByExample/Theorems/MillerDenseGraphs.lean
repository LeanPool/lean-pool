/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerGraphFusion
public import Mathlib.Analysis.Real.Cardinality

/-!
# Continuous graphs with a prescribed dense trace and countable avoidance

Enumerating a nonempty countable basis turns the graph-fusion construction
into density of the exact prescribed-set trace. A disjoint countable set
is avoided point by point, and the resulting graph can approximate any
initial continuous function arbitrarily closely.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.MillerGraphs

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ZeroDimensionalSpace X] [T1Space X] [SecondCountableTopology X] [Nonempty X]

/-- A graph with dense prescribed trace can avoid a nonempty countable disjoint set. -/
theorem exists_dense_trace_graph_of_nonempty (T H : Set (X × ℝ)) (hT : Dense T)
    (hH : H.Countable) (hHne : H.Nonempty) (hdis : Disjoint H T)
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), dist g f < ε ∧ (∀ p ∈ H, g p.1 ≠ p.2) ∧
      Dense {x | (x, g x) ∈ T} := by
  classical
  obtain ⟨q, hq⟩ := hH.exists_eq_range hHne
  have hqH (n : ℕ) : q n ∈ H := hq ▸ mem_range_self n
  obtain ⟨B, hBc, hBempty, hBbasis⟩ := exists_countable_basis X
  have hBne : B.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨V, hVB, _, _⟩ := hBbasis.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨V, hVB⟩
  obtain ⟨U, hU⟩ := hBc.exists_eq_range hBne
  have hUB (n : ℕ) : U n ∈ B := hU ▸ mem_range_self n
  obtain ⟨g, hg, havoid, hhit⟩ := exists_graph_of_sequences T hT q
    (fun n ↦ hdis.notMem_of_mem_left (hqH n)) U
    (fun n ↦ hBbasis.isOpen (hUB n))
    (fun n ↦ Set.nonempty_iff_ne_empty.mpr (fun he ↦ hBempty (he ▸ hUB n))) f hε
  refine ⟨g, hg, ?_, hBbasis.dense_iff.mpr ?_⟩
  · intro p hp
    obtain ⟨n, rfl⟩ := hq ▸ hp
    exact havoid n
  · intro V hVB _
    obtain ⟨n, rfl⟩ := hU ▸ hVB
    obtain ⟨x, hxU, hxT⟩ := hhit n
    exact ⟨x, hxU, hxT⟩

omit [TopologicalSpace X] [CompactSpace X] [ZeroDimensionalSpace X] [T1Space X]
  [SecondCountableTopology X] in
/-- A countable prescribed set omits some point in a nonempty product with the real line. -/
theorem exists_point_notMem_countable {T : Set (X × ℝ)} (hT : T.Countable) :
    ∃ p : X × ℝ, p ∉ T := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hcount : (Prod.snd '' T).Countable := hT.image Prod.snd
  have hne : Prod.snd '' T ≠ univ := fun he ↦ Set.not_countable_univ (he ▸ hcount)
  have hyex : ∃ y, y ∉ Prod.snd '' T := by
    by_contra h
    push Not at h
    exact hne (eq_univ_of_forall h)
  obtain ⟨y, hy⟩ := hyex
  exact ⟨(x, y), fun hp ↦ hy ⟨(x, y), hp, rfl⟩⟩

/-- A graph has dense prescribed countable trace while avoiding a disjoint countable set. -/
theorem exists_dense_trace_graph (T H : Set (X × ℝ)) (hT : Dense T) (hTc : T.Countable)
    (hH : H.Countable) (hdis : Disjoint H T) (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), dist g f < ε ∧ (∀ p ∈ H, g p.1 ≠ p.2) ∧
      Dense {x | (x, g x) ∈ T} := by
  obtain ⟨p, hp⟩ := exists_point_notMem_countable hTc
  have hd : Disjoint (insert p H) T := disjoint_insert_left.mpr ⟨hp, hdis⟩
  obtain ⟨g, hg, havoid, hdense⟩ := exists_dense_trace_graph_of_nonempty T (insert p H) hT
    (hH.insert p) (insert_nonempty p H) hd f hε
  exact ⟨g, hg, fun q hq ↦ havoid q (mem_insert_of_mem _ hq), hdense⟩

end TopologyByExample.MillerGraphs
