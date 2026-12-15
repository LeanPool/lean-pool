/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClopenDispersionTreeCuts
public import LeanPool.TopologyByExample.Theorems.ClosedSetMetricCollapse
public import LeanPool.TopologyByExample.Theorems.ClopenFunctionSpaceTree

/-!
# A Polish dispersion-point space with no countable clopen pi-base in its puncture

The upper ports in the complete tree of compact-transversal seeds are
identified and the resulting set is given the shortcut metric. The collapsed
point is a dispersion point. Its puncture retains both the failure of a
countable clopen algebra pi-base and the Polish binary function group.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.ClopenDispersionTree

/-- Identify all upper ports in the complete tree and use the shortcut metric. -/
abbrev Space := ClosedSetMetricCollapse.Space collapseSet

instance : CompleteSpace Space :=
  ClosedSetMetricCollapse.completeSpace collapseSet collapseSet_nonempty

instance : PolishSpace Space :=
  ClosedSetMetricCollapse.polishSpace collapseSet collapseSet_nonempty

/-- The point representing every upper collapse port. -/
def point : Space := ClosedSetMetricCollapse.apex collapseSet collapseSet_nonempty

instance : Nonempty Space := ⟨point⟩

instance : Nontrivial Space := by
  refine ⟨⟨ClosedSetMetricCollapse.mk collapseSet (node []), point, ?_⟩⟩
  intro h
  exact node_notMem_collapseSet []
    ((ClosedSetMetricCollapse.mk_eq_apex_iff collapseSet isClosed_collapseSet
      collapseSet_nonempty (node [])).mp h)

instance : HasDispersionPoint Space :=
  ClosedSetMetricCollapse.hasDispersionPoint_of_transversal collapseSet isClosed_collapseSet
    collapseSet_nonempty (fun _ ↦ clopen_meets_collapseSet)

/-- Removing the identified point recovers the tree with its upper ports deleted. -/
def punctureHomeomorph : PuncturedTree ≃ₜ {z : Space // z ≠ point} :=
  ClosedSetMetricCollapse.punctureHomeomorph collapseSet isClosed_collapseSet collapseSet_nonempty

/-- The puncture of the actual Polish dispersion space has no countable clopen algebra pi-base. -/
theorem puncture_no_countable_clopen_pi_base
    (H : ℕ → Set {z : Space // z ≠ point}) (hH : ∀ n, IsClopen (H n))
    (hne : ∀ n, (H n).Nonempty) :
    ∃ U : Set {z : Space // z ≠ point}, IsClopen U ∧ U.Nonempty ∧ ∀ n, ¬H n ⊆ U := by
  let e := punctureHomeomorph
  obtain ⟨U, hU, hUne, havoid⟩ := punctured_no_countable_clopen_pi_base
    (fun n ↦ e ⁻¹' H n) (fun n ↦ (hH n).preimage e.continuous)
    (fun n ↦ e.surjective.nonempty_preimage.mpr (hne n))
  refine ⟨e.symm ⁻¹' U, hU.preimage e.symm.continuous,
    e.symm.surjective.nonempty_preimage.mpr hUne, ?_⟩
  intro n hsub
  apply havoid n
  intro x hx
  simpa using hsub hx

instance : PolishSpace C({z : Space // z ≠ point}, Bool) :=
  (punctureHomeomorph.symm.arrowCongr (Homeomorph.refl Bool)).isClosedEmbedding.polishSpace

/-- Despite its clopen pi-base obstruction, the puncture has a Polish binary function group. -/
theorem polish_binary_function_group_puncture :
    PolishSpace C({z : Space // z ≠ point}, Bool) ∧
      IsTopologicalAddGroup C({z : Space // z ≠ point}, Bool) :=
  ⟨inferInstance, inferInstance⟩

end TopologyByExample.ClopenDispersionTree
