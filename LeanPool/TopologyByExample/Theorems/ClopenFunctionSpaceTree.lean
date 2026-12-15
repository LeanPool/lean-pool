/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClopenFunctionSpaceCover
public import LeanPool.TopologyByExample.Theorems.ClopenFunctionSpaceSeed
public import LeanPool.TopologyByExample.Theorems.ClopenDispersionTreePorts
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.Ring.BooleanRing

/-!
# Polish binary function spaces on the clopen-transversal tree

The tree's closed seed pieces form a countable locally finite cover. Their
binary function spaces are countable discrete, and the compact-open space of
global binary functions is the closed space of compatible tuples.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology
open scoped BooleanRingOfBooleanAlgebra

namespace TopologyByExample.ClopenDispersionTree

open ClopenFunctionSpace

/-- Normalizing the seed metric preserves its Polish binary function space. -/
theorem polishSpace_binary_seed : PolishSpace C(Seed, Bool) := by
  let e := ClopenTransversalSeed.normalizedHomeomorph.arrowCongr (Homeomorph.refl Bool)
  exact e.isClosedEmbedding.polishSpace

/-- Each closed seed piece has a Polish binary function space. -/
theorem polishSpace_binary_piece (s : Node) : PolishSpace C(range (ofSeed s), Bool) := by
  let : PolishSpace C(Seed, Bool) := polishSpace_binary_seed
  let e : range (ofSeed s) ≃ₜ Seed := (isometry_ofSeed s).isEmbedding.toHomeomorph.symm
  exact (e.arrowCongr (Homeomorph.refl Bool)).isClosedEmbedding.polishSpace

instance : PolishSpace C(Tree, Bool) := by
  let (s : Node) := polishSpace_binary_piece s
  exact polishSpace_of_closed_cover (fun s ↦ range (ofSeed s)) iUnion_range_ofSeed
    locallyFinite_ofSeed isClosed_range_ofSeed

/-- Binary functions on the tree form a Polish group under pointwise addition modulo two. -/
theorem polish_binary_function_group_tree :
    PolishSpace C(Tree, Bool) ∧ IsTopologicalAddGroup C(Tree, Bool) :=
  ⟨inferInstance, inferInstance⟩

/-- Every surviving punctured-seed piece has a Polish binary function space. -/
theorem polishSpace_binary_punctured_piece (s : Node) :
    PolishSpace C(range (puncturedOfSeed s), Bool) := by
  let e : range (puncturedOfSeed s) ≃ₜ ClopenTransversalSeed.Punctured :=
    (isEmbedding_puncturedOfSeed s).toHomeomorph.symm
  exact (e.arrowCongr (Homeomorph.refl Bool)).isClosedEmbedding.polishSpace

instance : PolishSpace C(PuncturedTree, Bool) := by
  let (s : Node) := polishSpace_binary_punctured_piece s
  exact polishSpace_of_closed_cover (fun s ↦ range (puncturedOfSeed s))
    iUnion_range_puncturedOfSeed locallyFinite_puncturedOfSeed isClosed_range_puncturedOfSeed

/-- Binary functions on the punctured tree form a Polish group under addition modulo two. -/
theorem polish_binary_function_group_puncturedTree :
    PolishSpace C(PuncturedTree, Bool) ∧ IsTopologicalAddGroup C(PuncturedTree, Bool) :=
  ⟨inferInstance, inferInstance⟩

end TopologyByExample.ClopenDispersionTree
