/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.DiscreteSubset

/-!
# Countable extent

A topological space has *countable extent* if every uncountable subset has an accumulation
point; equivalently, every closed discrete subset is countable. We state it as
`∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s)`.

## Main statements

* `TopologyByExample.isClosed_and_isDiscrete_iff_forall_not_accPt`: a set is closed and discrete
  iff it has no accumulation point.
* `TopologyByExample.countableExtent_iff`: the two forms of countable extent agree.
* `TopologyByExample.countableExtent_of_lindelofSpace`: a Lindelöf space has countable extent.
* `TopologyByExample.countable_of_countableExtent`: a discrete space with countable extent is
  countable.

## Tags

extent, closed discrete set, accumulation point, Lindelöf

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- A set is closed and discrete if and only if no point is an accumulation point of it. -/
theorem isClosed_and_isDiscrete_iff_forall_not_accPt {s : Set X} :
    IsClosed s ∧ IsDiscrete s ↔ ∀ x, ¬AccPt x (𝓟 s) := by
  rw [isClosed_and_discrete_iff]
  refine forall_congr' fun x ↦ ?_
  rw [AccPt, not_neBot, disjoint_iff]

/-- Every uncountable set has an accumulation point if and only if every closed discrete set is
countable. -/
theorem countableExtent_iff :
    (∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s)) ↔
      ∀ s : Set X, IsClosed s → IsDiscrete s → s.Countable := by
  refine forall_congr' fun s ↦ ?_
  rw [not_imp_comm, not_exists, ← isClosed_and_isDiscrete_iff_forall_not_accPt, and_imp]

/-- A Lindelöf space has countable extent: a closed discrete subset of it is Lindelöf and
discrete, hence countable. -/
theorem countableExtent_of_lindelofSpace [LindelofSpace X] :
    ∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s) :=
  countableExtent_iff.2 fun _ hc hd ↦ hc.isLindelof.countable_of_isDiscrete hd

/-- A discrete space with countable extent is countable, the whole space being closed and
discrete. -/
theorem countable_of_countableExtent [DiscreteTopology X]
    (h : ∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s)) : Countable X :=
  countable_univ_iff.1 (countableExtent_iff.1 h _ isClosed_univ IsDiscrete.univ)

end TopologyByExample
