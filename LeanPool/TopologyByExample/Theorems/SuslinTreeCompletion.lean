/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SuslinTreeOrder
public import LeanPool.TopologyByExample.Theorems.SuslinCarrier
public import Mathlib.Topology.Order.Completion

/-!
# From a normal binary Souslin tree to a complete Suslin line

The Dedekind completion of the lexicographic node order is compact and densely
ordered. The node order embeds densely and continuously, so its countable
chain condition passes to the completion. Removing the endpoints produces a
conditionally complete, nonseparable ccc dense line without endpoints.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace DedekindCut
namespace TopologyByExample.SuslinLine.BinarySouslinTree

variable (T : BinarySouslinTree)

/-- The Dedekind completion of the lexicographic node order. -/
abbrev Completion := DedekindCut T.Node

instance : TopologicalSpace T.Completion := Preorder.topology _
instance : OrderTopology T.Completion := ⟨rfl⟩

instance : Nontrivial T.Completion :=
  (principalEmbedding (α := T.Node)).injective.nontrivial

/-- A principal cut lies strictly between any two distinct cuts after refining
the interval once. -/
theorem exists_principal_between {a b : T.Completion} (hab : a < b) :
    ∃ t : T.Node, a < principal t ∧ principal t < b := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨t, hat, htc⟩ := DedekindCut.lt_iff_exists.mp hac
  exact ⟨t, hat, htc.trans_lt hcb⟩

/-- The original node order embeds densely into its completion. -/
theorem denseRange_principal : DenseRange (principal : T.Node → T.Completion) := by
  apply dense_iff_inter_open.mpr
  intro U hU hn
  obtain ⟨a, b, hab, hsub⟩ := hU.exists_Ioo_subset hn
  obtain ⟨t, ht⟩ := T.exists_principal_between hab
  exact ⟨principal t, hsub ht, mem_range_self t⟩

/-- The completion map is a topological embedding. -/
theorem isEmbedding_principal : IsEmbedding (principal : T.Node → T.Completion) := by
  have hi := induced_orderTopology (principal : T.Node → T.Completion)
    DedekindCut.principal_lt_principal (fun h ↦ T.exists_principal_between h)
  refine ⟨⟨?_⟩, (principalEmbedding (α := T.Node)).injective⟩
  exact (OrderTopology.topology_eq_generate_intervals (α := T.Node)).trans
    hi.topology_eq_generate_intervals.symm

/-- Dense continuous images preserve the countable chain condition. -/
theorem completion_ccc : ∀ S : Set (Set T.Completion),
    (∀ U ∈ S, IsOpen U ∧ U.Nonempty) → S.PairwiseDisjoint id → S.Countable := by
  intro S hS hd
  apply (countable_setOf_preimage_nonempty_of_ccc
    (DedekindCut.continuous_principal (α := T.Node)) T.ccc (fun U hU ↦ (hS U hU).1) hd).mono
  intro U hU
  exact ⟨hU, T.denseRange_principal.exists_mem_open (hS U hU).1 (hS U hU).2⟩

/-- Principal cuts are never endpoints. -/
theorem principal_mem_interior (t : T.Node) : principal t ∈ Ioo (⊥ : T.Completion) ⊤ :=
  ⟨bot_lt_iff_ne_bot.mpr (fun h ↦ (not_lt_bot
    ((DedekindCut.principal_lt_principal.mpr (T.left_lt t)).trans_eq h))),
   lt_top_iff_ne_top.mpr (fun h ↦ (not_top_lt
    (h ▸ DedekindCut.principal_lt_principal.mpr (T.lt_right t))))⟩

/-- The complete endpoint-free line inside the completion. -/
abbrev Interior := Ioo (⊥ : T.Completion) ⊤

instance : Inhabited T.Interior :=
  ⟨⟨principal (Classical.arbitrary T.Node), T.principal_mem_interior _⟩⟩

instance : Nontrivial T.Interior := by
  let t : T.Node := Classical.arbitrary T.Node
  refine ⟨⟨⟨principal t, T.principal_mem_interior t⟩,
    ⟨principal (T.right t), T.principal_mem_interior _⟩, ?_⟩⟩
  intro h
  exact (DedekindCut.principal_lt_principal.mpr (T.lt_right t)).ne
    (congrArg Subtype.val h)

/-- The nonseparable node order prevents separability of the complete interior. -/
theorem interior_not_separable : ¬SeparableSpace T.Interior := by
  intro h
  let := h
  let : SecondCountableTopology T.Interior :=
    SecondCountableTopology.of_separableSpace_orderTopology T.Interior
  have hi : IsEmbedding (fun t : T.Node ↦
      (⟨principal t, T.principal_mem_interior t⟩ : T.Interior)) :=
    T.isEmbedding_principal.codRestrict _ _
  let : SecondCountableTopology T.Node := hi.secondCountableTopology
  exact T.not_separable inferInstance

/-- The complete line constructed from the purely combinatorial tree. -/
def standardLine : StandardLine where
  Carrier := T.Interior
  order := inferInstance
  dense := inferInstance
  noMin := inferInstance
  noMax := inferInstance
  nontrivial := inferInstance
  topology := inferInstance
  orderTopology := inferInstance
  ccc := ccc_of_isOpenEmbedding isOpen_Ioo.isOpenEmbedding_subtypeVal T.completion_ccc
  nonseparable := T.interior_not_separable

end BinarySouslinTree

/-- A normal binary Souslin tree yields a complete Suslin line. -/
theorem existsSuslinLine_of_binarySouslinTree (h : ExistsBinarySouslinTree) : ExistsSuslinLine :=
  ⟨(Classical.choice h).standardLine⟩

end TopologyByExample.SuslinLine
