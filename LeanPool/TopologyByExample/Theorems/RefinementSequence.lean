/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Compactness.Compact

/-!
# Convergent sequences for dense-open refinements

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section
open Set Filter Topology
namespace TopologyByExample

/-- Every point of a first-countable perfect Baire space is approached by a countable
set with dense complement, whose only possible missing limit is that point. -/
theorem exists_refinement_sequence_set {X : Type*} [TopologicalSpace X]
    [T2Space X] [FirstCountableTopology X] [PerfectSpace X] [BaireSpace X] (p : X) :
    ∃ K : Set X, K.Countable ∧ p ∉ K ∧ p ∈ closure K ∧
      IsClosed (insert p K) ∧ Dense Kᶜ := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp ((dense_compl_singleton p) p)
  refine ⟨range u, countable_range u, ?_, ?_, ht.isCompact_insert_range.isClosed, ?_⟩
  · rintro ⟨n, hn⟩
    exact hu n (by simpa using hn)
  · exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => mem_range_self n)
  · have hd : Dense (⋂ n, ({u n}ᶜ : Set X)) :=
      dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
        (fun n => dense_compl_singleton (u n))
    simpa only [← compl_iUnion, iUnion_singleton_eq_range] using hd

end TopologyByExample
