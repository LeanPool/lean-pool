/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.OrderedCCC

/-!
# A nowhere-separable open part of a nonseparable ccc space

A maximal disjoint family of separable nonempty open sets is countable.
Its union cannot be dense in a nonseparable space. The complement of its
closure is therefore a nonempty open set containing no nonempty separable
open subset. For a dense linear order, one can choose an interval inside it.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- A nonseparable ccc space has a nonempty open part without separable open subsets. -/
theorem exists_open_nowhere_separable_of_ccc {X : Type*} [TopologicalSpace X]
    (hccc : ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) (hns : ¬SeparableSpace X) :
    ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧
      ∀ V ⊆ O, IsOpen V → V.Nonempty → ¬SeparableSpace V := by
  classical
  let F : Set (Set X) := {V | IsOpen V ∧ V.Nonempty ∧ SeparableSpace V}
  obtain ⟨M, hMF, hMd, hmax⟩ := exists_maximal_disjoint_subfamily F
  have hMc : M.Countable := hccc M (fun V hV ↦ ⟨(hMF hV).1, (hMF hV).2.1⟩) hMd
  let : Countable M := hMc.to_subtype
  have hsep : IsSeparable (⋃ V : M, V.val) := IsSeparable.iUnion fun V ↦ by
    let : SeparableSpace V.val := (hMF V.property).2.2
    exact IsSeparable.of_subtype V.val
  have hnd : ¬Dense (⋃ V : M, V.val) := fun hd ↦ hns (hd.isSeparable_iff.mp hsep)
  have hne : (closure (⋃ V : M, V.val))ᶜ.Nonempty := by
    apply nonempty_compl.mpr
    intro he
    exact hnd (dense_iff_closure_eq.mpr he)
  refine ⟨_, isClosed_closure.isOpen_compl, hne, ?_⟩
  intro V hVO hVo hVne hVs
  have hd : ∀ U ∈ M, Disjoint V U := by
    intro U hU
    apply Set.disjoint_left.mpr
    intro x hxV hxU
    exact hVO hxV (subset_closure (mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩))
  have hVM := hmax V ⟨hVo, hVne, hVs⟩ hd
  exact (Set.not_nonempty_iff_eq_empty.mpr (disjoint_self.mp (hd V hVM))) hVne

/-- A nonseparable ccc dense linear order contains a nowhere-separable open interval. -/
theorem exists_nowhere_separable_interval_of_ccc {X : Type*} [LinearOrder X]
    [DenselyOrdered X] [Nontrivial X] [TopologicalSpace X] [OrderTopology X]
    (hccc : ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) (hns : ¬SeparableSpace X) :
    ∃ a b : X, a < b ∧
      ∀ c d : X, c < d → Ioo c d ⊆ Ioo a b → ¬SeparableSpace (Ioo c d) := by
  obtain ⟨O, hOo, hOne, hO⟩ := exists_open_nowhere_separable_of_ccc hccc hns
  obtain ⟨a, b, hab, hsub⟩ := hOo.exists_Ioo_subset hOne
  exact ⟨a, b, hab, fun c d hcd hcdab ↦
    hO _ (hcdab.trans hsub) isOpen_Ioo (nonempty_Ioo.mpr hcd)⟩

end TopologyByExample
