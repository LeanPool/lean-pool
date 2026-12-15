/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.LongRay
import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.LexicographicSum

/-!
# The long line

The *long line* is two copies of the long ray glued at their least points, one of them reversed:
the open long ray with its order reversed, followed by the long ray, with the order topology. In
the long line every point has a neighbourhood that is an open interval homeomorphic to an open
interval of the reals, and every countable set is bounded on both sides.

## Choice of type

We take `LongLine := OpenLongRayᵒᵈ ⊕ₗ LongRay`, the lexicographic sum, with `Preorder.topology`.
The reversed open long ray has no greatest element and the long ray has a least element `0`, which
is therefore the supremum of the reversed part: there is no gap and no jump at the junction.
(Reversing the whole long ray instead would give two adjacent points `0` and `0'`, and a
disconnected space.) The long line is a conditionally complete linear order
(`TopologyByExample.SumLex.exists_isLUB`), and every closed interval has a countable order-dense
subset (`TopologyByExample.SumLex.exists_countable_dense`), so, as for the long ray, every
nontrivial closed interval is homeomorphic to `[0, 1]`; it is path connected and first countable.

## Main statements

* `TopologyByExample.LongLine.exists_linearOrder_orderTopology`,
  `instFirstCountableTopology`, `instPathPreconnectedSpace`, `instWeaklyLocallyCompactSpace`,
  `instSeqCompactSpace`, `not_compactSpace`, `not_countableChainCondition`,
  `not_perfectlyNormalSpace`;
* `TopologyByExample.LongLine.nonempty_homeomorph_Icc`: every `[x, y]` with `x < y` is an arc;
* `TopologyByExample.LongLine.isOpenEmbedding_ofOpenLongRay`: the open long ray is the open
  subspace of points above `0`.

## Tags

long line, long ray, lexicographic sum, order topology, non-metrizable manifold

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace OrderDual

namespace TopologyByExample

/-- The long line: the open long ray with its order reversed, followed by the long ray, with (via
`TopologyByExample.LongLine.instTopologicalSpace`) the order topology. -/
abbrev LongLine : Type := OpenLongRayᵒᵈ ⊕ₗ LongRay

namespace OpenLongRay

/-- Every closed initial segment `(←, b]` of the open long ray has a countable order-dense
subset. -/
theorem exists_countable_dense_Iic (b : OpenLongRay) : ∃ D : Set OpenLongRay, D.Countable ∧
    ∀ x y, x < y → y ≤ b → ∃ d ∈ D, x < d ∧ d < y := by
  obtain ⟨D, hD, hd⟩ := LongRay.exists_countable_dense_Iic (b : LongRay)
  refine ⟨Subtype.val ⁻¹' D, hD.preimage Subtype.val_injective, fun x y hxy hy ↦ ?_⟩
  obtain ⟨d, hdD, hxd, hdy⟩ := hd x y hxy hy
  exact ⟨⟨d, mem_Ioi.2 (x.property.trans hxd)⟩, hdD, hxd, hdy⟩

end OpenLongRay

namespace LongLine

open Sum.Lex

/-- The long line carries the order topology. -/
noncomputable instance instTopologicalSpace : TopologicalSpace LongLine := Preorder.topology _

/-- The topology of the long line is its order topology. -/
instance instOrderTopology : OrderTopology LongLine := ⟨rfl⟩

/-- The long line is nonempty. -/
noncomputable instance instInhabited : Inhabited LongLine := ⟨toLex (Sum.inr ⊥)⟩

/-- The long line has at least two points. -/
instance instNontrivial : Nontrivial LongLine :=
  ⟨⟨toLex (Sum.inr ⊥), toLex (Sum.inl (toDual (OpenLongRay.r 0))), (inl_lt_inr _ _).ne'⟩⟩

/-- The long line has no greatest element. -/
instance instNoMaxOrder : NoMaxOrder LongLine := inferInstance

/-- The long line has no least element. -/
instance instNoMinOrder : NoMinOrder LongLine := inferInstance

/-- The long line is densely ordered. -/
instance instDenselyOrdered : DenselyOrdered LongLine := inferInstance

/-- Every nonempty subset of the long line with an upper bound has a least upper bound. -/
theorem exists_isLUB (s : Set LongLine) (hs : s.Nonempty) (hb : BddAbove s) : ∃ x, IsLUB s x :=
  SumLex.exists_isLUB s hs hb

/-- The long line is a conditionally complete linear order. -/
noncomputable instance instConditionallyCompleteLinearOrder :
    ConditionallyCompleteLinearOrder LongLine :=
  conditionallyCompleteLinearOrderOfExistsIsLUB LongLine exists_isLUB

/-- Every closed interval of the long line has a countable order-dense subset. -/
theorem exists_countable_dense (a b : LongLine) : ∃ D : Set LongLine, D.Countable ∧
    ∀ x y, a ≤ x → x < y → y ≤ b → ∃ d ∈ D, x < d ∧ d < y := by
  refine SumLex.exists_countable_dense (fun a ↦ ?_) LongRay.exists_countable_dense_Iic a b
  obtain ⟨D, hD, hd⟩ := OpenLongRay.exists_countable_dense_Iic (ofDual a)
  refine ⟨ofDual ⁻¹' D, hD.preimage ofDual.injective, fun x y hx hxy ↦ ?_⟩
  obtain ⟨d, hdD, h₁, h₂⟩ := hd (ofDual y) (ofDual x) hxy hx
  exact ⟨toDual d, hdD, h₂, h₁⟩

/-- **Every closed interval `[x, y]`, `x < y`, of the long line is homeomorphic to `[0, 1]`.** -/
theorem nonempty_homeomorph_Icc {x y : LongLine} (h : x < y) :
    Nonempty (Icc x y ≃ₜ unitInterval) :=
  let ⟨_, hD, hd⟩ := exists_countable_dense x y
  nonempty_homeomorph_Icc_of_countable_dense h hD hd

/-- Every countable subset of the long line is bounded above and below. -/
theorem bddAbove_bddBelow_of_countable {s : Set LongLine} (hs : s.Countable) :
    BddAbove s ∧ BddBelow s := by
  obtain ⟨u, hu⟩ := LongRay.bddAbove_of_countable
    (hs.preimage (toLex.injective.comp Sum.inr_injective) :
      ((fun y : LongRay ↦ toLex (Sum.inr y : OpenLongRayᵒᵈ ⊕ LongRay)) ⁻¹' s).Countable)
  obtain ⟨w, hw⟩ := OpenLongRay.bddAbove_of_countable
    (hs.preimage (toLex.injective.comp (Sum.inl_injective.comp toDual.injective)) :
      ((fun x : OpenLongRay ↦ toLex (Sum.inl (toDual x) : OpenLongRayᵒᵈ ⊕ LongRay)) ⁻¹'
        s).Countable)
  refine ⟨⟨toLex (Sum.inr u), fun z hz ↦ ?_⟩, ⟨toLex (Sum.inl (toDual w)), fun z hz ↦ ?_⟩⟩
  · obtain ⟨z | z, rfl⟩ := toLex.surjective z
    · exact inl_le_inr _ _
    · exact inr_le_inr_iff.2 (hu hz)
  · obtain ⟨z | z, rfl⟩ := toLex.surjective z
    · exact inl_le_inl_iff.2 (toDual_le.2 (hw (show toLex (Sum.inl (toDual (ofDual z))) ∈ s
        from hz)))
    · exact inl_le_inr _ _

/-! ### The values -/

/-- The long line is linearly orderable: its topology is the order topology of a linear order. -/
theorem exists_linearOrder_orderTopology :
    ∃ o : LinearOrder LongLine, @OrderTopology LongLine _ o.toPreorder :=
  ⟨inferInstance, inferInstance⟩

/-- The long line is first countable. -/
instance instFirstCountableTopology : FirstCountableTopology LongLine :=
  firstCountableTopology_of_countable_dense exists_countable_dense

/-- The long line is path connected: every closed interval is an arc. -/
instance instPathPreconnectedSpace : PathPreconnectedSpace LongLine :=
  pathPreconnectedSpace_of_countable_dense exists_countable_dense

/-- The long line is weakly locally compact: its closed intervals are compact. -/
instance instWeaklyLocallyCompactSpace : WeaklyLocallyCompactSpace LongLine :=
  weaklyLocallyCompactSpace_of_compactIccSpace

/-- The long line is sequentially compact: a sequence is bounded on both sides, so it lies in a
compact interval, and the long line is first countable. -/
instance instSeqCompactSpace : SeqCompactSpace LongLine :=
  seqCompactSpace_of_countable_bddAbove_bddBelow fun _ hs ↦ bddAbove_bddBelow_of_countable hs

/-- The long line is not compact: it has no greatest element. -/
theorem not_compactSpace : ¬CompactSpace LongLine := not_compactSpace_of_noMaxOrder

/-! ### The open long ray inside the long line -/

/-- The inclusion of the open long ray in the long line as the points above `0`. -/
def ofOpenLongRay (p : OpenLongRay) : LongLine := toLex (Sum.inr (p : LongRay))

/-- The open long ray is the set of points of the long line above `0`. -/
theorem range_ofOpenLongRay : range ofOpenLongRay = Ioi (toLex (Sum.inr ⊥)) := by
  ext z
  obtain ⟨z | z, rfl⟩ := toLex.surjective z
  · refine ⟨?_, fun h ↦ absurd h not_inr_lt_inl⟩
    rintro ⟨p, hp⟩
    exact absurd (toLex.injective hp) Sum.inr_ne_inl
  · refine ⟨?_, fun h ↦ ⟨⟨z, inr_lt_inr_iff.1 h⟩, rfl⟩⟩
    rintro ⟨p, hp⟩
    rw [← hp]
    exact inr_lt_inr_iff.2 p.property

/-- The open long ray is an open subspace of the long line. -/
theorem isOpenEmbedding_ofOpenLongRay : IsOpenEmbedding ofOpenLongRay := by
  have hmono : StrictMono ofOpenLongRay := fun _ _ h ↦ inr_lt_inr_iff.2 h
  refine ⟨hmono.isEmbedding_of_ordConnected ?_, ?_⟩
  · rw [range_ofOpenLongRay]
    exact ordConnected_Ioi
  · rw [range_ofOpenLongRay]
    exact isOpen_Ioi

/-- The long line does not satisfy the countable chain condition, since its open subspace, the
open long ray, does not. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set LongLine), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable :=
  not_countableChainCondition_of_isOpenEmbedding isOpenEmbedding_ofOpenLongRay
    OpenLongRay.not_countableChainCondition

/-- The long line is not perfectly normal, since its subspace, the open long ray, is not. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace LongLine := fun _ ↦
  OpenLongRay.not_perfectlyNormalSpace
    isOpenEmbedding_ofOpenLongRay.isInducing.perfectlyNormalSpace

end LongLine

end TopologyByExample
