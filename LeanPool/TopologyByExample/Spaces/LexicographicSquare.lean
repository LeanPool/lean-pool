/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.T5
public import Mathlib.Topology.UnitInterval
import LeanPool.TopologyByExample.Spaces.UnitInterval
import LeanPool.TopologyByExample.Theorems.Category
import LeanPool.TopologyByExample.Theorems.CompactnessVariants
public import LeanPool.TopologyByExample.Theorems.Connectedness
import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
import LeanPool.TopologyByExample.Theorems.CountableChainCondition
import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.ProdLex
import LeanPool.TopologyByExample.Theorems.Separation
import LeanPool.TopologyByExample.Theorems.SeparationVariants

/-!
# The lexicographically ordered unit square

The lexicographically ordered unit square is `[0, 1] × [0, 1]` with the lexicographic order,
`(a, b) < (c, d)` iff `a < c`, or `a = c` and `b < d`, and the order topology. It is compact,
connected, first countable and Hausdorff, but not separable: the vertical open segments
`{x} × (0, 1)` are uncountably many pairwise disjoint nonempty open sets. In particular it is
not second countable and not metrizable.

We represent it as `unitInterval ×ₗ unitInterval`, Mathlib's lexicographic product of two copies
of `unitInterval`, with the topology `Preorder.topology` and an `OrderTopology` instance (the same
setup as Mathlib's `Counterexamples/SeparableNotSecondCountable.lean` uses for `ℝ ×ₗ Bool`).
Mathlib already gives `Lex (unitInterval × unitInterval)` its linear order and bounded order, and
no topology, so the order topology can be put on it without a diamond; every topological fact is
then a fact about the order topology, and Mathlib's results on order topologies apply directly.
(The factors carry their usual subspace topology, which is their order topology; it is used only
to obtain countable cofinal sequences in `unitInterval`.)

Compactness comes from Mathlib's instance `compactSpace_of_completeLinearOrder` once we show that
a lexicographic product of complete linear orders is a complete linear order. That, and the other
general facts about lexicographic products used here, are in `TopologyByExample.Theorems.ProdLex`.

## Main definitions

* `TopologyByExample.LexicographicSquare`: the type `unitInterval ×ₗ unitInterval`, with the
  order topology.

## Main statements

* `TopologyByExample.LexicographicSquare.exists_completeLinearOrder_orderTopology`
* `TopologyByExample.LexicographicSquare.instFirstCountableTopology`
* `TopologyByExample.LexicographicSquare.not_countableChainCondition`
* `TopologyByExample.LexicographicSquare.not_separableSpace`
* `TopologyByExample.LexicographicSquare.instCompactSpace`
* `TopologyByExample.LexicographicSquare.instLindelofSpace`
* `TopologyByExample.LexicographicSquare.instT2Space`
* `TopologyByExample.LexicographicSquare.instConnectedSpace`
* `TopologyByExample.LexicographicSquare.not_secondCountableTopology`
* `TopologyByExample.LexicographicSquare.not_metrizableSpace`

## Separation axioms

* `TopologyByExample.LexicographicSquare.not_perfectlyNormalSpace`: the lexicographic square is not
  perfectly normal.

## Connectedness and paths

The lexicographic square is locally connected, as every densely ordered conditionally complete
linear order is (`TopologyByExample.LexicographicSquare.instLocallyConnectedSpace`). Paths never
leave a vertical fibre `{x} × [0, 1]`: if a path joined two points with first coordinates `x < y`,
its image would be connected, hence would contain every point between them, and in particular the
open vertical segments `{z} × (0, 1)` for `x < z < y`; their preimages would be uncountably many
pairwise disjoint nonempty open subsets of `[0, 1]`, which is impossible since `[0, 1]` is
separable. Conversely each fibre is a copy of `[0, 1]`, so two points are joined by a path exactly
when they lie in the same fibre (`TopologyByExample.LexicographicSquare.joined_iff`). Hence the
lexicographic square, although connected, is neither path connected nor locally path connected
(`TopologyByExample.LexicographicSquare.not_pathPreconnectedSpace`,
`TopologyByExample.LexicographicSquare.not_locallyPathConnectedSpace`).

## References

* L. A. Steen and J. A. Seebach, *Counterexamples in Topology*, Example 48.

## Tags

lexicographic order, order topology, unit square, separable, first countable, compact

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace TopologyByExample

/-! ### The lexicographically ordered unit square -/

/-- The unit interval is uncountable. -/
instance instUncountableUnitInterval : Uncountable unitInterval := by
  rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_Icc_real zero_lt_one]
  exact Cardinal.aleph0_lt_continuum

/-- The lexicographically ordered unit square: `[0, 1] × [0, 1]` with the lexicographic order
and (via `TopologyByExample.LexicographicSquare.instTopologicalSpace`) its order topology. -/
abbrev LexicographicSquare : Type := unitInterval ×ₗ unitInterval

namespace LexicographicSquare

/-- The lexicographic square carries the order topology. -/
instance instTopologicalSpace : TopologicalSpace LexicographicSquare := Preorder.topology _

/-- The topology of the lexicographic square is its order topology. -/
instance instOrderTopology : OrderTopology LexicographicSquare := ⟨rfl⟩

/-- The lexicographic square is first countable. -/
instance instFirstCountableTopology : FirstCountableTopology LexicographicSquare :=
  ProdLex.firstCountableTopology

/-- The lexicographic square is the order topology of a complete linear order. -/
theorem exists_completeLinearOrder_orderTopology :
    ∃ o : CompleteLinearOrder LexicographicSquare, letI := o; OrderTopology LexicographicSquare :=
  ⟨ProdLex.instCompleteLinearOrder, instOrderTopology⟩

/-- The lexicographic square does not satisfy the countable chain condition: the vertical open
segments `{x} × (0, 1)` are uncountably many pairwise disjoint nonempty open sets. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set LexicographicSquare), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := by
  obtain ⟨b, hb₀, hb₁⟩ := exists_between (show (0 : unitInterval) < 1 from zero_lt_one)
  exact ProdLex.not_countableChainCondition hb₀ hb₁

/-- The lexicographic square is not separable: the vertical open segments `{x} × (0, 1)` are
uncountably many pairwise disjoint nonempty open sets. -/
theorem not_separableSpace : ¬SeparableSpace LexicographicSquare := fun _ ↦
  not_countableChainCondition countableChainCondition_of_separableSpace

/-- The lexicographic square is compact, being a complete linear order with the order topology. -/
instance instCompactSpace : CompactSpace LexicographicSquare := inferInstance

/-- The lexicographic square is Lindelöf, being compact. -/
instance instLindelofSpace : LindelofSpace LexicographicSquare := inferInstance

/-- The lexicographic square is Hausdorff, as is every order topology. -/
instance instT2Space : T2Space LexicographicSquare := inferInstance

/-- The lexicographic square is connected, being a densely ordered complete linear order with the
order topology. -/
instance instConnectedSpace : ConnectedSpace LexicographicSquare where
  toNonempty := inferInstance

/-- The lexicographic square is not second countable, since it is not separable. -/
theorem not_secondCountableTopology : ¬SecondCountableTopology LexicographicSquare :=
  fun _ ↦ not_separableSpace inferInstance

/-- The lexicographic square is not metrizable: a compact metrizable space is second countable. -/
theorem not_metrizableSpace : ¬MetrizableSpace LexicographicSquare :=
  fun _ ↦ not_secondCountableTopology inferInstance

/-! ### Perfect normality -/

/-- The lexicographic square is not perfectly normal: a Lindelöf perfectly normal space is
hereditarily Lindelöf, hence satisfies the countable chain condition, which the lexicographic
square does not. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace LexicographicSquare := fun _ ↦
  have := hereditarilyLindelofSpace_of_lindelofSpace_of_perfectlyNormalSpace
    (X := LexicographicSquare)
  not_countableChainCondition countableChainCondition_of_hereditarilyLindelofSpace

/-! ### Connectedness and paths -/

/-- The lexicographic square is locally connected. -/
instance instLocallyConnectedSpace : LocallyConnectedSpace LexicographicSquare :=
  locallyConnectedSpace_of_orderTopology

/-- If the first coordinate of `a` is smaller than that of `b`, then no path joins `a` to `b`:
the preimages of the vertical open segments between them would be uncountably many pairwise
disjoint nonempty open subsets of `[0, 1]`. -/
theorem not_joined_of_fst_lt {a b : LexicographicSquare} (h : (ofLex a).1 < (ofLex b).1) :
    ¬Joined a b := by
  rintro ⟨γ⟩
  have hsub : Icc a b ⊆ range γ :=
    (isPreconnected_range γ.continuous).Icc_subset ⟨0, γ.source⟩ ⟨1, γ.target⟩
  let f : unitInterval → Set unitInterval := fun z ↦ γ ⁻¹' Ioo (toLex (z, 0)) (toLex (z, 1))
  have hhalf : (0 : unitInterval) < ⟨1 / 2, by norm_num, by norm_num⟩ ∧
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) < 1 :=
    ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  refine UnitInterval.not_countable_Ioo h (PairwiseDisjoint.countable_of_isOpen (s := f) ?_
    (fun z _ ↦ isOpen_Ioo.preimage γ.continuous) fun z hz ↦ ?_)
  · intro z _ w _ hzw
    exact (Set.disjoint_left.2 fun p hpz hpw ↦ hzw
      ((ProdLex.fst_eq_of_mem_Ioo hpz).symm.trans (ProdLex.fst_eq_of_mem_Ioo hpw))).preimage γ
  · set m : LexicographicSquare := toLex (z, ⟨1 / 2, by norm_num, by norm_num⟩)
    have hm : m ∈ Icc a b :=
      ⟨(Prod.Lex.lt_iff.2 (Or.inl hz.1)).le, (Prod.Lex.lt_iff.2 (Or.inl hz.2)).le⟩
    obtain ⟨s, hs⟩ := hsub hm
    refine ⟨s, ?_⟩
    simp only [f, mem_preimage, hs]
    exact ⟨Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hhalf.1⟩),
      Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hhalf.2⟩)⟩

/-- Two points of the lexicographic square joined by a path have the same first coordinate:
every path stays in one vertical fibre. -/
theorem fst_eq_of_joined {a b : LexicographicSquare} (h : Joined a b) :
    (ofLex a).1 = (ofLex b).1 := by
  rcases lt_trichotomy (ofLex a).1 (ofLex b).1 with hab | hab | hab
  · exact absurd h (not_joined_of_fst_lt hab)
  · exact hab
  · exact absurd h.symm (not_joined_of_fst_lt hab)

/-- The map `t ↦ (x, t)` from `[0, 1]` onto the vertical fibre over `x` is continuous. -/
theorem continuous_toLex_mk (x : unitInterval) :
    Continuous fun t : unitInterval ↦ (toLex (x, t) : LexicographicSquare) := by
  let J : Set LexicographicSquare := Icc (toLex (x, 0)) (toLex (x, 1))
  have hmem (t : unitInterval) : toLex (x, t) ∈ J :=
    ⟨Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, unitInterval.nonneg'⟩),
      Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, unitInterval.le_one'⟩)⟩
  let g : unitInterval → J := fun t ↦ ⟨toLex (x, t), hmem t⟩
  have hmono : Monotone g := fun s t hst ↦
    Subtype.mk_le_mk.2 (Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, hst⟩))
  have hsurj : Function.Surjective g := by
    rintro ⟨p, hp1, hp2⟩
    have hfst : (ofLex p).1 = x :=
      le_antisymm (Prod.Lex.monotone_fst _ _ hp2) (Prod.Lex.monotone_fst _ _ hp1)
    refine ⟨(ofLex p).2, Subtype.ext ?_⟩
    change toLex (x, (ofLex p).2) = p
    rw [← hfst]
    rfl
  exact continuous_subtype_val.comp (hmono.continuous_of_surjective hsurj)

/-- Two points of the lexicographic square are joined by a path if and only if they have the same
first coordinate: the path components are the vertical fibres. -/
theorem joined_iff {a b : LexicographicSquare} : Joined a b ↔ (ofLex a).1 = (ofLex b).1 := by
  refine ⟨fst_eq_of_joined, fun h ↦ ?_⟩
  obtain ⟨γ⟩ : Joined (ofLex a).2 (ofLex b).2 := UnitInterval.joined _ _
  refine ⟨⟨⟨fun t ↦ toLex ((ofLex a).1, γ t),
    (continuous_toLex_mk _).comp γ.continuous⟩, ?_, ?_⟩⟩
  · simp
  · simp only [Path.target]
    rw [h]
    rfl

/-- The lexicographic square is not path connected: no path joins its least element `(0, 0)` to
its greatest element `(1, 1)`. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace LexicographicSquare := fun h ↦
  zero_ne_one (α := unitInterval)
    (fst_eq_of_joined (h.joined (toLex (0, 0)) (toLex (1, 1))))

/-- The lexicographic square is not locally path connected: a connected, locally path connected
space is path connected. -/
theorem not_locallyPathConnectedSpace : ¬LocallyPathConnectedSpace LexicographicSquare :=
  fun _ ↦ not_pathPreconnectedSpace pathPreconnectedSpace_of_locallyPathConnectedSpace

end LexicographicSquare

end TopologyByExample

namespace TopologyByExample

open Set Filter Topology TopologicalSpace

/-! ### Further properties -/

namespace LexicographicSquare

/-- The lexicographic square is not totally path disconnected: a vertical segment is a path
joining two distinct points. -/
theorem not_totallyPathDisconnectedSpace : ¬TotallyPathDisconnectedSpace LexicographicSquare :=
  fun ⟨h⟩ ↦ by
    have := h (toLex (0, 0)) (toLex (0, 1)) (joined_iff.2 rfl)
    simp at this

end LexicographicSquare

end TopologyByExample
