/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import LeanPool.TopologyByExample.Theorems.NowhereSeparable
public import LeanPool.TopologyByExample.Theorems.OrderedPaths
public import LeanPool.TopologyByExample.Theorems.OrderedPerfectNormal
import Mathlib.Order.CompleteLatticeIntervals

/-!
# A nowhere-separable interval of a standard Suslin line

The existence hypothesis uses only the usual complete dense endpoint-free
nonseparable ccc linear order. A nowhere-separable interval is chosen by
the maximal disjoint-family argument, rather than imposed as an additional
existence assumption. Its order and topology are inherited from that line.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.SuslinLine

/-- The standard order-theoretic data of a Suslin line. -/
structure StandardLine where
  /-- The underlying set. -/
  Carrier : Type
  /-- Conditional completeness of the linear order. -/
  order : ConditionallyCompleteLinearOrder Carrier
  /-- Density of the order. -/
  dense : @DenselyOrdered Carrier order.toLT
  /-- There is no least point. -/
  noMin : @NoMinOrder Carrier order.toLT
  /-- There is no greatest point. -/
  noMax : @NoMaxOrder Carrier order.toLT
  /-- There are at least two points. -/
  nontrivial : Nontrivial Carrier
  /-- The topology. -/
  topology : TopologicalSpace Carrier
  /-- The topology is the order topology. -/
  orderTopology : @OrderTopology Carrier topology order.toPreorder
  /-- Pairwise disjoint nonempty open families are countable. -/
  ccc : ∀ S : Set (Set Carrier), (∀ U ∈ S, @IsOpen Carrier topology U ∧ U.Nonempty) →
    S.PairwiseDisjoint id → S.Countable
  /-- The line is nonseparable. -/
  nonseparable : ¬@SeparableSpace Carrier topology

attribute [instance] StandardLine.order StandardLine.dense StandardLine.noMin
  StandardLine.noMax StandardLine.nontrivial StandardLine.topology StandardLine.orderTopology

/-- The standard existence of a Suslin line, without any added profile assumptions. -/
def ExistsSuslinLine : Prop := Nonempty StandardLine

namespace StandardLine

variable (L : StandardLine)

/-- The nonseparable interval reduction applied to the given line. -/
theorem exists_interval : ∃ a b : L.Carrier, a < b ∧
    ∀ c d : L.Carrier, c < d → Ioo c d ⊆ Ioo a b → ¬SeparableSpace (Ioo c d) :=
  exists_nowhere_separable_interval_of_ccc L.ccc L.nonseparable

/-- Left endpoint of the selected interval. -/
def left : L.Carrier := L.exists_interval.choose

/-- Right endpoint of the selected interval. -/
def right : L.Carrier := L.exists_interval.choose_spec.choose

/-- The selected interval has distinct ordered endpoints. -/
theorem left_lt_right : L.left < L.right := L.exists_interval.choose_spec.choose_spec.1

/-- Every nonempty open interval inside the selected interval is nonseparable. -/
theorem interval_nonseparable (c d : L.Carrier) (hcd : c < d)
    (hsub : Ioo c d ⊆ Ioo L.left L.right) : ¬SeparableSpace (Ioo c d) :=
  L.exists_interval.choose_spec.choose_spec.2 c d hcd hsub

/-- The actual selected open interval, with its inherited topology. -/
abbrev Reduced := Ioo L.left L.right

instance : Inhabited L.Reduced :=
  ⟨⟨(exists_between L.left_lt_right).choose,
    (exists_between L.left_lt_right).choose_spec⟩⟩

/-- The selected line retains the countable chain condition. -/
theorem reduced_ccc : ∀ S : Set (Set L.Reduced),
    (∀ U ∈ S, IsOpen U ∧ U.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
  ccc_of_isOpenEmbedding isOpen_Ioo.isOpenEmbedding_subtypeVal L.ccc

/-- The selected interval is nonseparable. -/
theorem reduced_nonseparable : ¬SeparableSpace L.Reduced :=
  L.interval_nonseparable _ _ L.left_lt_right subset_rfl

/-- Every nonempty open subinterval of the selected line is nonseparable. -/
theorem reduced_interval_nonseparable (c d : L.Reduced) (hcd : c < d) :
    ¬SeparableSpace (Ioo c d) := by
  intro hsep
  let : SeparableSpace (Ioo c d) := hsep
  have hs : IsSeparable (Ioo c d : Set L.Reduced) := IsSeparable.of_subtype _
  have him : IsSeparable (Ioo c.val d.val : Set L.Carrier) := by
    rw [← image_subtype_val_Ioo c d]
    exact hs.image continuous_subtype_val
  apply L.interval_nonseparable c.val d.val hcd
    (fun x hx ↦ ⟨c.property.1.trans hx.1, hx.2.trans d.property.2⟩)
  exact separableSpace_of_isOpen_isSeparable isOpen_Ioo him

instance : FirstCountableTopology L.Reduced :=
  firstCountableTopology_of_ccc_dense_order L.reduced_ccc

instance : SigmaCompactSpace L.Reduced := sigmaCompactSpace_of_ccc_order L.reduced_ccc

instance : LocallyConnectedSpace L.Reduced :=
  locallyConnectedSpace_of_complete_dense_order L.Reduced

instance : PerfectlyNormalSpace L.Reduced :=
  perfectlyNormalSpace_of_ccc_complete_order L.Reduced L.reduced_ccc

instance : TotallyPathDisconnectedSpace L.Reduced :=
  totallyPathDisconnectedSpace_of_no_separable_interval L.reduced_interval_nonseparable

end StandardLine

end TopologyByExample.SuslinLine
