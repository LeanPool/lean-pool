/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Nat
import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalan
public import LeanPool.TopologyByExample.Spaces.OmegaOne
import LeanPool.TopologyByExample.Theorems.Category
import LeanPool.TopologyByExample.Theorems.Compactness
import LeanPool.TopologyByExample.Theorems.CompactnessVariants
import LeanPool.TopologyByExample.Theorems.Connectedness
import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
import LeanPool.TopologyByExample.Theorems.CountableChainCondition
import LeanPool.TopologyByExample.Theorems.Disconnectedness
import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.Paracompactness
import LeanPool.TopologyByExample.Theorems.Separation
import LeanPool.TopologyByExample.Theorems.SeparationVariants
import LeanPool.TopologyByExample.Theorems.WellOrder

/-!
# The first `ω₁` levels of the Franklin–Rajagopalan space

The open subspace `FR₁` of the Franklin–Rajagopalan space `FR` consisting of the natural numbers
and the indices whose ordinal is countable. When `𝔱 = ℵ₁` it is the whole space; in general it is
a ZFC example of a separable, first countable, normal space that is not Lindelöf.

It is Hausdorff and locally compact (an open subspace of `FR`), separable (the natural numbers are
dense), and first countable in ZFC, since every index in it has countably many predecessors. Its
indices form a closed copy of `ω₁`, so it is neither Lindelöf nor perfectly normal.

*Normality.* An increasing sequence of indices below `ω₁` converges to its supremum, which is
again below `ω₁`; so of two disjoint closed sets one has its indices bounded by some `b < ω₁`. Such
a closed set `A` is the union of the compact set `A ∩ downSetOf b` and the set `A \ downSetOf b`,
which consists of natural numbers, hence is open, and is closed; a compact set together with a
disjoint clopen set has disjoint neighbourhoods from any disjoint closed set in a regular space.
(Unlike in `FR`, `A` itself need not be compact: when `𝔱 > ℵ₁` a pseudo-intersection of the first
`ω₁` members of the tower is an infinite closed discrete set of natural numbers.)

*Countable and sequential compactness* are independent of ZFC: if `𝔱 = ℵ₁` the space is `FR`,
which is sequentially compact; if `𝔱 > ℵ₁` the infinite closed discrete set above shows it is not
countably compact.

*Complete normality.* The successor indices form a discrete subspace of cardinality `ℵ₁` of a
separable space, so if the space is completely normal then `2 ^ ℵ₁ ≤ 𝔠`. It is completely normal
if `FR` is. Whether it is completely normal when `2 ^ ℵ₁ = 𝔠` is open here.

The sum `FR₁ ⊕ ℕ` with the discrete natural numbers has the same values except that it is not
countably (or sequentially) compact, in ZFC. The normality argument uses
`TopologyByExample.separatedNhds_union_of_isCompact_of_isClopen`
(`TopologyByExample.Theorems.Separation`).

## Main definitions

* `TopologyByExample.FranklinRajagopalanInitial`: the space, the subtype of
  `TopologyByExample.FranklinRajagopalan.initialSet`.
* `TopologyByExample.FranklinRajagopalan.initialIndex`: the index of a countable ordinal.
* `TopologyByExample.FranklinRajagopalanInitial.natPoint`,
  `TopologyByExample.FranklinRajagopalanInitial.indexPoint`: the points.
* `TopologyByExample.FranklinRajagopalanInitial.downSetOf`: the compact open sets
  `downSet (initialIndex x)`.

## Main statements

* `TopologyByExample.FranklinRajagopalan.isOpen_initialSet`,
  `TopologyByExample.FranklinRajagopalan.initialSet_eq_univ_iff`: the subspace is open, and is the
  whole space exactly when `𝔱 = ℵ₁`.
* Instances: `LocallyCompactSpace`, `WeaklyLocallyCompactSpace`, `T2Space`, `SeparableSpace`,
  `FirstCountableTopology`, `NormalSpace`.
* `TopologyByExample.FranklinRajagopalanInitial.isClosedEmbedding_indexPoint`: the indices are a
  closed copy of `ω₁`.
* `TopologyByExample.FranklinRajagopalanInitial.not_lindelofSpace`,
  `TopologyByExample.FranklinRajagopalanInitial.not_compactSpace`,
  `TopologyByExample.FranklinRajagopalanInitial.not_perfectlyNormalSpace`.
* `TopologyByExample.FranklinRajagopalanInitial.countablyCompactSpace_iff`,
  `TopologyByExample.FranklinRajagopalanInitial.seqCompactSpace_iff`: countably and sequentially
  compact exactly when `𝔱 = ℵ₁`.
* `TopologyByExample.FranklinRajagopalanInitial.two_pow_aleph_one_le_continuum`: if completely
  normal then `2 ^ ℵ₁ ≤ 𝔠`.
* `TopologyByExample.FranklinRajagopalanInitial.instZeroDimensionalSpace`: the space is
  zero-dimensional, a subspace of the zero-dimensional space `FR`.

The values of the sum `FR₁ ⊕ ℕ`
(`TopologyByExample.FranklinRajagopalanInitial.not_countablyCompactSpace_sum_nat` and its
neighbours) are in `TopologyByExample.Spaces.FranklinRajagopalanSums`.

## Tags

Franklin–Rajagopalan space, tower, normal, first countable, separable, not Lindelöf

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Order TopologicalSpace
open Cardinal hiding univ
open scoped TopologyByExample Ordinal

namespace TopologyByExample

namespace FranklinRajagopalan

/-! ### The indices below `ω₁` -/

/-- The index of the tower whose ordinal is the countable ordinal `x`. -/
def initialIndex (x : OmegaOne) : Index :=
  Ordinal.ToType.mk ⟨OmegaOne.toOrd x,
    (OmegaOne.toOrd_lt_omega_one x).trans_le omega_one_le_towerLength⟩

/-- The ordinal of `initialIndex x` is the ordinal of `x`. -/
@[simp]
theorem towerOrd_initialIndex (x : OmegaOne) : towerOrd (initialIndex x) = OmegaOne.toOrd x :=
  towerOrd_mk _

/-- The ordinal of `initialIndex x` is countable. -/
theorem towerOrd_initialIndex_lt (x : OmegaOne) : towerOrd (initialIndex x) < ω₁ := by
  simpa using OmegaOne.toOrd_lt_omega_one x

/-- `initialIndex` is strictly monotone. -/
theorem initialIndex_strictMono : StrictMono initialIndex := fun x y h ↦
  towerOrd_lt_towerOrd.1 (by simpa using OmegaOne.toOrd_lt_toOrd.2 h)

/-- `initialIndex` is injective. -/
theorem initialIndex_injective : Function.Injective initialIndex :=
  initialIndex_strictMono.injective

/-- `initialIndex` reflects and preserves `<`. -/
@[simp]
theorem initialIndex_lt_initialIndex {x y : OmegaOne} :
    initialIndex x < initialIndex y ↔ x < y :=
  initialIndex_strictMono.lt_iff_lt

/-- `initialIndex` reflects and preserves `≤`. -/
@[simp]
theorem initialIndex_le_initialIndex {x y : OmegaOne} :
    initialIndex x ≤ initialIndex y ↔ x ≤ y :=
  initialIndex_strictMono.le_iff_le

/-- Every index with a countable ordinal is `initialIndex x` for some `x`. -/
theorem exists_initialIndex_eq {i : Index} (hi : towerOrd i < ω₁) : ∃ x, initialIndex x = i :=
  ⟨OmegaOne.mk ⟨towerOrd i, hi⟩, towerOrd_injective (by simp)⟩

/-- The range of `initialIndex` is the set of indices with countable ordinal. -/
theorem range_initialIndex : range initialIndex = {i | towerOrd i < ω₁} := by
  ext i
  exact ⟨by rintro ⟨x, rfl⟩; exact towerOrd_initialIndex_lt x, exists_initialIndex_eq⟩

/-- An index with countable ordinal has countably many predecessors. -/
theorem countable_Iio_of_towerOrd_lt {i : Index} (hi : towerOrd i < ω₁) : (Iio i).Countable :=
  ((countable_Iio_of_lt_omega_one hi).preimage towerOrd_injective).mono
    fun _ hj ↦ towerOrd_lt_towerOrd.2 hj

/-- An index with countably many predecessors has a countable neighbourhood basis. -/
theorem isCountablyGenerated_nhds_index {i : Index} (hi : (Iio i).Countable) :
    (𝓝 (index i)).IsCountablyGenerated := by
  have hc : (Iio (i : WithBot Index)).Countable := by
    refine ((hi.image ((↑) : Index → WithBot Index)).insert ⊥).mono fun g hg ↦ ?_
    induction g with
    | bot => exact mem_insert _ _
    | coe γ => exact mem_insert_of_mem _ ⟨γ, WithBot.coe_lt_coe.1 hg, rfl⟩
  have hb : (𝓝 (index i)).HasCountableBasis (fun p : WithBot Index × Finset ℕ ↦ p.1 < i)
      fun p ↦ basic p.1 i p.2 :=
    ⟨hasBasis_nhds_index i, (hc.prod countable_univ).mono fun p (hp : p.1 < i) ↦
      (⟨hp, mem_univ _⟩ : p ∈ Iio (i : WithBot Index) ×ˢ univ)⟩
  exact hb.isCountablyGenerated

/-- If `𝔱 > ℵ₁`, the first `ω₁` members of the tower have an infinite pseudo-intersection: an
infinite set of natural numbers meeting each `cotower i`, for `i` of countable ordinal, in a
finite set. (A tower of length `ω₁` would give `𝔱 = ℵ₁`.) -/
theorem exists_infinite_forall_finite_inter_cotower (h : 𝔱 ≠ ℵ₁) :
    ∃ S : Set ℕ, S.Infinite ∧ ∀ x : OmegaOne, (S ∩ cotower (initialIndex x)).Finite := by
  by_contra hcon
  push Not at hcon
  have hT : IsTower (shiftedTower ∘ initialIndex) :=
    { infinite := fun _ ↦ isTower_shiftedTower.infinite _
      almostSubset_of_le := fun _ _ hxy ↦
        isTower_shiftedTower.almostSubset_of_le (initialIndex_strictMono.monotone hxy)
      infinite_sdiff_of_lt := fun _ _ hxy ↦
        isTower_shiftedTower.infinite_sdiff_of_lt (initialIndex_strictMono hxy)
      exists_not_almostSubset := fun S hS ↦ by
        obtain ⟨x, hx⟩ := hcon S hS
        refine ⟨x, fun hsub ↦ hx ?_⟩
        simpa [almostSubset_iff, cotower, sdiff_eq] using hsub }
  have hmk : #OmegaOne = ℵ₁ := by
    rw [OmegaOne, mk_toType, Ordinal.card_omega]
  exact h (le_antisymm (hmk ▸ towerNumber_le_mk hT) aleph_one_le_towerNumber)

/-- The set of points of the Franklin–Rajagopalan space below `ω₁`: the natural numbers and the
indices with countable ordinal. -/
def initialSet : Set FranklinRajagopalan := range nat ∪ index '' {i | towerOrd i < ω₁}

/-- Every natural number lies in `initialSet`. -/
@[simp]
theorem nat_mem_initialSet (n : ℕ) : nat n ∈ initialSet :=
  Or.inl ⟨n, rfl⟩

/-- An index lies in `initialSet` iff its ordinal is countable. -/
@[simp]
theorem index_mem_initialSet {i : Index} : index i ∈ initialSet ↔ towerOrd i < ω₁ := by
  constructor
  · rintro (⟨n, hn⟩ | ⟨j, hj, hji⟩)
    · exact absurd hn (nat_ne_index n i)
    · rwa [← index_injective hji]
  · exact fun h ↦ Or.inr ⟨i, h, rfl⟩

/-- `downSet i` lies in `initialSet` when `i` has countable ordinal. -/
theorem downSet_subset_initialSet {i : Index} (hi : towerOrd i < ω₁) :
    downSet i ⊆ initialSet := by
  intro x hx
  cases x with
  | nat n => exact nat_mem_initialSet n
  | index j =>
    exact index_mem_initialSet.2 ((towerOrd_le_towerOrd.2 (index_mem_downSet.1 hx)).trans_lt hi)

/-- `initialSet` is open. -/
theorem isOpen_initialSet : IsOpen initialSet := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  cases x with
  | nat n =>
    exact mem_of_superset ((isOpen_singleton_nat n).mem_nhds rfl) (singleton_subset_iff.2 hx)
  | index i =>
    exact mem_of_superset (downSet_mem_nhds i)
      (downSet_subset_initialSet (index_mem_initialSet.1 hx))

/-- **`initialSet` is the whole space exactly when `𝔱 = ℵ₁`.** -/
theorem initialSet_eq_univ_iff : initialSet = univ ↔ 𝔱 = ℵ₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ eq_univ_of_forall fun x ↦ ?_⟩
  · by_contra hne
    obtain ⟨i, hi, -⟩ := exists_not_countable_Iio_of_towerNumber_ne hne
    have : index i ∈ initialSet := by rw [h]; exact mem_univ _
    exact (index_mem_initialSet.1 this).ne hi
  · cases x with
    | nat n => exact nat_mem_initialSet n
    | index i =>
      exact index_mem_initialSet.2
        ((towerNumber_eq_aleph_one_iff_towerLength_eq.1 h) ▸ towerOrd_lt_towerLength i)

end FranklinRajagopalan

open FranklinRajagopalan

/-- The first `ω₁` levels of the Franklin–Rajagopalan space: the open subspace `initialSet` of
the natural numbers and the indices with countable ordinal. -/
abbrev FranklinRajagopalanInitial : Type := FranklinRajagopalan.initialSet

namespace FranklinRajagopalanInitial

/-- The natural number `n` as a point of the space. -/
def natPoint (n : ℕ) : FranklinRajagopalanInitial := ⟨nat n, nat_mem_initialSet n⟩

/-- The index of countable ordinal `x` as a point of the space. -/
def indexPoint (x : OmegaOne) : FranklinRajagopalanInitial :=
  ⟨index (initialIndex x), index_mem_initialSet.2 (towerOrd_initialIndex_lt x)⟩

/-- Every point is a natural number or an index of countable ordinal. -/
theorem natPoint_or_indexPoint (y : FranklinRajagopalanInitial) :
    (∃ n, y = natPoint n) ∨ ∃ x, y = indexPoint x := by
  obtain ⟨z, hz⟩ := y
  cases z with
  | nat n => exact Or.inl ⟨n, rfl⟩
  | index i =>
    obtain ⟨x, rfl⟩ := exists_initialIndex_eq (index_mem_initialSet.1 hz)
    exact Or.inr ⟨x, rfl⟩

/-- `natPoint` is injective. -/
@[simp]
theorem natPoint_inj {m n : ℕ} : natPoint m = natPoint n ↔ m = n := by
  simp [natPoint]

/-- The inclusion into the Franklin–Rajagopalan space is an open embedding. -/
theorem isOpenEmbedding_val :
    IsOpenEmbedding ((↑) : FranklinRajagopalanInitial → FranklinRajagopalan) :=
  isOpen_initialSet.isOpenEmbedding_subtypeVal

/-- A set of natural numbers is open. -/
theorem isOpen_of_forall_eq_natPoint {s : Set FranklinRajagopalanInitial}
    (h : ∀ y ∈ s, ∃ n, y = natPoint n) : IsOpen s := by
  refine isOpen_iff_forall_mem_open.2 fun y hy ↦ ?_
  obtain ⟨n, rfl⟩ := h y hy
  refine ⟨{natPoint n}, singleton_subset_iff.2 hy, ?_, rfl⟩
  have : ((↑) : FranklinRajagopalanInitial → FranklinRajagopalan) ⁻¹' {nat n} =
      {natPoint n} := by
    ext ⟨z, hz⟩
    simp [natPoint, Subtype.ext_iff]
  rw [← this]
  exact (isOpen_singleton_nat n).preimage continuous_subtype_val

/-! ### Basic properties -/

/-- The space is locally compact, being an open subspace of a locally compact space. -/
instance instLocallyCompactSpace : LocallyCompactSpace FranklinRajagopalanInitial :=
  isOpen_initialSet.locallyCompactSpace

/-- The space is weakly locally compact. -/
instance instWeaklyLocallyCompactSpace : WeaklyLocallyCompactSpace FranklinRajagopalanInitial :=
  inferInstance

/-- The space is Hausdorff. -/
instance instT2Space : T2Space FranklinRajagopalanInitial := inferInstance

/-- The space is separable, being an open subspace of a separable space (the natural numbers are
dense). -/
instance instSeparableSpace : SeparableSpace FranklinRajagopalanInitial :=
  isOpenEmbedding_val.separableSpace

/-- **The space is first countable, in ZFC**: every index in it has countably many predecessors,
hence countably many basic neighbourhoods. -/
instance instFirstCountableTopology : FirstCountableTopology FranklinRajagopalanInitial := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_⟩
  rw [nhds_subtype]
  cases z with
  | nat n =>
    rw [nhds_nat]
    infer_instance
  | index i =>
    have := isCountablyGenerated_nhds_index
      (countable_Iio_of_towerOrd_lt (index_mem_initialSet.1 hz))
    infer_instance

/-! ### The indices: a closed copy of `ω₁` -/

/-- **The indices form a closed copy of `ω₁`**: `indexPoint` is a closed embedding. -/
theorem isClosedEmbedding_indexPoint : IsClosedEmbedding indexPoint := by
  let := Preorder.topology Index
  have : OrderTopology Index := ⟨rfl⟩
  have h₁ : IsEmbedding initialIndex := initialIndex_strictMono.isEmbedding_of_ordConnected (by
    rw [range_initialIndex]
    exact ⟨fun _ _ _ hb _ hc ↦ (towerOrd_le_towerOrd.2 hc.2).trans_lt hb⟩)
  have h₂ : IsInducing (index ∘ initialIndex) :=
    (isClosedEmbedding_index.isEmbedding.comp h₁).isInducing
  refine ⟨⟨IsInducing.subtypeVal.of_comp_iff.1 h₂, fun x y h ↦
    initialIndex_injective (index_injective (congrArg Subtype.val h))⟩, ?_⟩
  have : range indexPoint = (↑) ⁻¹' range index := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨initialIndex x, congrArg Subtype.val hx⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨x, rfl⟩ := exists_initialIndex_eq (index_mem_initialSet.1 hz)
      exact ⟨x, rfl⟩
  rw [this]
  exact isClosed_range_index.preimage continuous_subtype_val

/-- **The space is not Lindelöf**: it contains a closed copy of `ω₁`. -/
theorem not_lindelofSpace : ¬LindelofSpace FranklinRajagopalanInitial := by
  have := not_LindelofSpace_iff.1 OmegaOne.not_lindelofSpace
  exact not_LindelofSpace_iff.2 isClosedEmbedding_indexPoint.nonLindelofSpace

/-- The space is not compact. -/
theorem not_compactSpace : ¬CompactSpace FranklinRajagopalanInitial := fun _ ↦
  not_lindelofSpace inferInstance

/-- **The space is not perfectly normal**: it contains a copy of `ω₁`, which is not. -/
theorem not_perfectlyNormalSpace : ¬PerfectlyNormalSpace FranklinRajagopalanInitial := fun _ ↦
  OmegaOne.not_perfectlyNormalSpace isClosedEmbedding_indexPoint.isInducing.perfectlyNormalSpace

/-! ### Normality -/

/-- If each `S n` is a cofinal subset of `ω₁`, there is a strictly increasing sequence with
`c n ∈ S n`. -/
theorem exists_strictMono_forall_mem {S : ℕ → Set OmegaOne} (h : ∀ n a, ∃ j ∈ S n, a < j) :
    ∃ c : ℕ → OmegaOne, StrictMono c ∧ ∀ n, c n ∈ S n := by
  choose f hfS hf using h
  let c : ℕ → OmegaOne := fun n ↦ Nat.rec (f 0 ⊥) (fun n d ↦ f (n + 1) d) n
  refine ⟨c, strictMono_nat_of_lt_succ fun n ↦ hf (n + 1) (c n), fun n ↦ ?_⟩
  cases n <;> exact hfS _ _

/-- Of two disjoint closed sets, at least one has its indices bounded below `ω₁`: otherwise
indices chosen alternately from the two, increasing, converge to an index lying in both. -/
theorem exists_forall_le_of_disjoint {A B : Set FranklinRajagopalanInitial} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) :
    (∃ b, ∀ x, indexPoint x ∈ A → x ≤ b) ∨ ∃ b, ∀ x, indexPoint x ∈ B → x ≤ b := by
  by_contra hcon
  simp only [not_or, not_exists, not_forall, not_le, exists_prop] at hcon
  obtain ⟨hA', hB'⟩ := hcon
  obtain ⟨c, hc, hcS⟩ := exists_strictMono_forall_mem
    (S := fun n ↦ if Even n then indexPoint ⁻¹' A else indexPoint ⁻¹' B) fun n a ↦ by
      split_ifs
      · exact hA' a
      · exact hB' a
  have ht : Tendsto (fun n ↦ indexPoint (c n)) atTop (𝓝 (indexPoint (⨆ n, c n))) :=
    (isClosedEmbedding_indexPoint.continuous.tendsto _).comp
      (tendsto_atTop_ciSup hc.monotone (OmegaOne.bddAbove_of_countable (countable_range c)))
  have hmem (C : Set FranklinRajagopalanInitial) (hC : IsClosed C) (f : ℕ → ℕ)
      (hf : Tendsto f atTop atTop) (hfC : ∀ k, indexPoint (c (f k)) ∈ C) :
      indexPoint (⨆ n, c n) ∈ C :=
    hC.mem_of_tendsto (ht.comp hf) (.of_forall hfC)
  refine disjoint_left.1 hAB
    (hmem A hA (fun k ↦ 2 * k) (StrictMono.tendsto_atTop fun a b h ↦ by omega) fun k ↦ ?_)
    (hmem B hB (fun k ↦ 2 * k + 1) (StrictMono.tendsto_atTop fun a b h ↦ by omega) fun k ↦ ?_)
  · simpa [even_two_mul] using hcS (2 * k)
  · simpa [Nat.not_even_two_mul_add_one] using hcS (2 * k + 1)

/-- The points of the space lying in `downSet (initialIndex x)`: the indices up to `x` and the
natural numbers in `cotower (initialIndex x)`. -/
def downSetOf (x : OmegaOne) : Set FranklinRajagopalanInitial :=
  (↑) ⁻¹' downSet (initialIndex x)

/-- `downSetOf x` is open. -/
theorem isOpen_downSetOf (x : OmegaOne) : IsOpen (downSetOf x) :=
  (isOpen_downSet _).preimage continuous_subtype_val

/-- `downSetOf x` is compact. -/
theorem isCompact_downSetOf (x : OmegaOne) : IsCompact (downSetOf x) := by
  rw [Subtype.isCompact_iff, downSetOf, Subtype.image_preimage_coe,
    inter_eq_right.2 (downSet_subset_initialSet (towerOrd_initialIndex_lt x))]
  exact isCompact_downSet _

/-- An index lies in `downSetOf x` iff it is at most `x`. -/
@[simp]
theorem indexPoint_mem_downSetOf {x y : OmegaOne} : indexPoint y ∈ downSetOf x ↔ y ≤ x := by
  simp [downSetOf, indexPoint]

/-- A closed set whose indices are at most `b` has disjoint neighbourhoods from every disjoint
closed set: it is the union of the compact set of its points in `downSetOf b` and a clopen set of
natural numbers. -/
theorem separatedNhds_of_forall_le {A B : Set FranklinRajagopalanInitial} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) {b : OmegaOne}
    (h : ∀ x, indexPoint x ∈ A → x ≤ b) : SeparatedNhds A B := by
  have hN : ∀ y ∈ A \ downSetOf b, ∃ n, y = natPoint n := by
    rintro y ⟨hyA, hyD⟩
    rcases natPoint_or_indexPoint y with hy | ⟨x, rfl⟩
    · exact hy
    · exact absurd (indexPoint_mem_downSetOf.2 (h x hyA)) hyD
  have hsep := separatedNhds_union_of_isCompact_of_isClopen
    ((isCompact_downSetOf b).of_isClosed_subset (hA.inter (isCompact_downSetOf b).isClosed)
      inter_subset_right)
    ⟨hA.sdiff (isOpen_downSetOf b), isOpen_of_forall_eq_natPoint hN⟩ hB
    (hAB.mono_left inter_subset_left) (hAB.mono_left sdiff_subset)
  rwa [inter_union_sdiff] at hsep

/-- **The space is normal.** Of two disjoint closed sets one has its indices bounded below some
`b < ω₁`; it is then the union of a compact set (its points in `downSetOf b`) and a clopen set of
natural numbers, and such a set has disjoint neighbourhoods from any disjoint closed set. -/
instance instNormalSpace : NormalSpace FranklinRajagopalanInitial where
  normal A B hA hB hAB := by
    rcases exists_forall_le_of_disjoint hA hB hAB with ⟨b, h⟩ | ⟨b, h⟩
    · exact separatedNhds_of_forall_le hA hB hAB h
    · exact (separatedNhds_of_forall_le hB hA hAB.symm h).symm

/-! ### Countable and sequential compactness: independent of ZFC -/

/-- **If `𝔱 = ℵ₁`, the space is the whole Franklin–Rajagopalan space.** -/
def homeomorphOfTowerNumberEq (h : 𝔱 = ℵ₁) : FranklinRajagopalanInitial ≃ₜ FranklinRajagopalan :=
  (Homeomorph.setCongr (initialSet_eq_univ_iff.2 h)).trans (Homeomorph.Set.univ _)

/-- If `𝔱 = ℵ₁`, the space is sequentially compact. -/
theorem seqCompactSpace_of_towerNumber_eq (h : 𝔱 = ℵ₁) :
    SeqCompactSpace FranklinRajagopalanInitial :=
  (homeomorphOfTowerNumberEq h).isClosedEmbedding.seqCompactSpace

/-- If `𝔱 = ℵ₁`, the space is countably compact. -/
theorem countablyCompactSpace_of_towerNumber_eq (h : 𝔱 = ℵ₁) :
    CountablyCompactSpace FranklinRajagopalanInitial :=
  (homeomorphOfTowerNumberEq h).isClosedEmbedding.countablyCompactSpace

/-- **If `𝔱 ≠ ℵ₁`, the space is not countably compact**: an infinite pseudo-intersection of the
first `ω₁` members of the tower is an infinite set of natural numbers meeting each
`downSetOf x` in a finite set, so a sequence enumerating it has no cluster point. -/
theorem not_countablyCompactSpace_of_towerNumber_ne (h : 𝔱 ≠ ℵ₁) :
    ¬CountablyCompactSpace FranklinRajagopalanInitial := fun hcc ↦ by
  obtain ⟨S, hS, hSx⟩ := exists_infinite_forall_finite_inter_cotower h
  let v : ℕ → ℕ := fun k ↦ (hS.natEmbedding S k : ℕ)
  have hvinj : Function.Injective v := fun a b hab ↦
    (hS.natEmbedding S).injective (Subtype.ext hab)
  have hvS (k : ℕ) : v k ∈ S := (hS.natEmbedding S k).property
  obtain ⟨y, -, hy⟩ := (isCountablyCompact_univ_iff.2 hcc).seq_clusterPt
    (fun k ↦ natPoint (v k)) (.of_forall fun _ ↦ mem_univ _)
  have key (U : Set FranklinRajagopalanInitial) (hU : U ∈ 𝓝 y)
      (hfin : {k | natPoint (v k) ∈ U}.Finite) : False :=
    Nat.frequently_atTop_iff_infinite.1 (mapClusterPt_iff_frequently.1 hy U hU) hfin
  rcases natPoint_or_indexPoint y with ⟨n, rfl⟩ | ⟨x, rfl⟩
  · refine key {natPoint n}
      ((isOpen_of_forall_eq_natPoint fun y hy ↦ ⟨n, hy⟩).mem_nhds rfl) ?_
    refine ((finite_singleton n).preimage hvinj.injOn).subset fun k hk ↦ ?_
    simpa using hk
  · refine key (downSetOf x) ((isOpen_downSetOf x).mem_nhds (indexPoint_mem_downSetOf.2 le_rfl))
      (((hSx x).preimage hvinj.injOn).subset fun k hk ↦ ⟨hvS k, ?_⟩)
    simpa [downSetOf, natPoint] using hk

/-- If `𝔱 ≠ ℵ₁`, the space is not sequentially compact. -/
theorem not_seqCompactSpace_of_towerNumber_ne (h : 𝔱 ≠ ℵ₁) :
    ¬SeqCompactSpace FranklinRajagopalanInitial := fun _ ↦
  not_countablyCompactSpace_of_towerNumber_ne h inferInstance

/-- **The space is countably compact exactly when `𝔱 = ℵ₁`.** -/
theorem countablyCompactSpace_iff : CountablyCompactSpace FranklinRajagopalanInitial ↔ 𝔱 = ℵ₁ :=
  ⟨fun hc ↦ by_contra fun h ↦ not_countablyCompactSpace_of_towerNumber_ne h hc,
    countablyCompactSpace_of_towerNumber_eq⟩

/-- **The space is sequentially compact exactly when `𝔱 = ℵ₁`.** -/
theorem seqCompactSpace_iff : SeqCompactSpace FranklinRajagopalanInitial ↔ 𝔱 = ℵ₁ :=
  ⟨fun hc ↦ by_contra fun h ↦ not_seqCompactSpace_of_towerNumber_ne h hc,
    seqCompactSpace_of_towerNumber_eq⟩

/-! ### Complete normality -/

/-- The successor indices form a discrete subspace. -/
theorem discreteTopology_range_indexPoint_succ :
    DiscreteTopology (range fun x : OmegaOne ↦ indexPoint (succ x)) := by
  rw [← isDiscrete_iff_discreteTopology, isDiscrete_iff_forall_mem_exists_isOpen]
  rintro _ ⟨x, rfl⟩
  obtain ⟨U, hU, hUx⟩ :=
    isClosedEmbedding_indexPoint.isInducing.isOpen_iff.1 (isOpen_singleton_succ x)
  refine ⟨U, hU, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨hyU, z, rfl⟩
    have : succ z ∈ indexPoint ⁻¹' U := hyU
    rw [hUx, mem_singleton_iff] at this
    simp [this]
  · rintro _ rfl
    exact ⟨(hUx.symm ▸ rfl : succ x ∈ indexPoint ⁻¹' U), x, rfl⟩

/-- **If the space is completely normal, then `2 ^ ℵ₁ ≤ 𝔠`**: the successor indices form a
discrete subspace of cardinality `ℵ₁` of a separable space. -/
theorem two_pow_aleph_one_le_continuum (h : CompletelyNormalSpace FranklinRajagopalanInitial) :
    2 ^ (ℵ₁ : Cardinal.{0}) ≤ 𝔠 := by
  have := discreteTopology_range_indexPoint_succ
  have hmk : #(range fun x : OmegaOne ↦ indexPoint (succ x)) = ℵ₁ := by
    rw [mk_range_eq (fun x : OmegaOne ↦ indexPoint (succ x))
      (isClosedEmbedding_indexPoint.injective.comp (succ_strictMono (α := OmegaOne)).injective),
      OmegaOne, mk_toType, Ordinal.card_omega]
  rw [← hmk]
  exact two_pow_mk_le_continuum_of_completelyNormalSpace

/-- If `𝔠 < 2 ^ ℵ₁`, the space is not completely normal. -/
theorem not_completelyNormalSpace_of_continuum_lt (h : 𝔠 < 2 ^ (ℵ₁ : Cardinal.{0})) :
    ¬CompletelyNormalSpace FranklinRajagopalanInitial := fun hcn ↦
  h.not_ge (two_pow_aleph_one_le_continuum hcn)

/-- Under the continuum hypothesis the space is not completely normal. -/
theorem not_completelyNormalSpace_of_continuum_eq_aleph_one (h : Cardinal.continuum.{0} = ℵ₁) :
    ¬CompletelyNormalSpace FranklinRajagopalanInitial :=
  not_completelyNormalSpace_of_continuum_lt (h ▸ cantor ℵ₁)

/-- If the Franklin–Rajagopalan space is completely normal, so is this subspace. -/
theorem completelyNormalSpace_of_completelyNormalSpace
    (h : CompletelyNormalSpace FranklinRajagopalan) :
    CompletelyNormalSpace FranklinRajagopalanInitial :=
  IsInducing.subtypeVal.completelyNormalSpace

/-! ### Compact open countable sets -/

/-- Each `downSetOf x` is countable. -/
theorem countable_downSetOf (x : OmegaOne) : (downSetOf x).Countable := by
  have hIic : (Iic (initialIndex x)).Countable := by
    rw [← insert_Iio]
    exact (countable_Iio_of_towerOrd_lt (towerOrd_initialIndex_lt x)).insert _
  refine ((((countable_range nat).union (hIic.image index))).preimage
    Subtype.val_injective).mono fun ⟨z, hz⟩ hzD ↦ ?_
  cases z with
  | nat n => exact Or.inl ⟨n, rfl⟩
  | index i => exact Or.inr ⟨i, index_mem_downSet.1 hzD, rfl⟩

/-- Every countable set of indices has compact closure: it lies in some `downSetOf b`, which is
compact and closed. -/
theorem isCompact_closure_image_indexPoint {s : Set OmegaOne} (hs : s.Countable) :
    IsCompact (closure (indexPoint '' s)) := by
  obtain ⟨b, hb⟩ := OmegaOne.bddAbove_of_countable hs
  refine (isCompact_downSetOf b).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isCompact_downSetOf b).isClosed)
  rintro _ ⟨x, hx, rfl⟩
  exact indexPoint_mem_downSetOf.2 (hb hx)

/-! ### The remaining separation axioms -/

/-- The space is T₀. -/
example : T0Space FranklinRajagopalanInitial := inferInstance

/-- The space is T₁. -/
example : T1Space FranklinRajagopalanInitial := inferInstance

/-- The space is Urysohn. -/
example : T25Space FranklinRajagopalanInitial := inferInstance

/-- The space is regular. -/
example : RegularSpace FranklinRajagopalanInitial := inferInstance

/-- The space is completely regular. -/
example : CompletelyRegularSpace FranklinRajagopalanInitial := inferInstance

/-! ### Connectedness -/

/-- The initial part of the Franklin–Rajagopalan space is zero-dimensional: it is a subspace of
the zero-dimensional Franklin–Rajagopalan space. -/
instance instZeroDimensionalSpace : ZeroDimensionalSpace FranklinRajagopalanInitial :=
  zeroDimensionalSpace_of_isInducing isOpenEmbedding_val.isInducing

end FranklinRajagopalanInitial

end TopologyByExample

namespace TopologyByExample

open Set Filter Topology TopologicalSpace Order
open scoped TopologyByExample

/-! ### The first `ω₁` levels -/

namespace FranklinRajagopalanInitial

open FranklinRajagopalan

/-- **The space is scattered**, as a subspace of the scattered Franklin–Rajagopalan space. -/
instance instScatteredSpace : ScatteredSpace FranklinRajagopalanInitial :=
  ScatteredSpace.of_injective Subtype.val_injective continuous_subtype_val

/-- **The space is countably paracompact**: its indices form a closed copy of `ω₁`, which is
countably compact, and every other point is isolated. -/
instance instCountablyParacompactSpace : CountablyParacompactSpace FranklinRajagopalanInitial := by
  refine countablyParacompactSpace_of_isCountablyCompact (K := range indexPoint) ?_
    fun y hy ↦ ?_
  · rw [← image_univ]
    exact (isCountablyCompact_univ_iff.2 inferInstance).image
      isClosedEmbedding_indexPoint.continuous
  · rcases natPoint_or_indexPoint y with ⟨n, rfl⟩ | ⟨x, rfl⟩
    · exact isOpen_of_forall_eq_natPoint fun z hz ↦ ⟨n, hz⟩
    · exact absurd (mem_range_self x) hy

/-- If `𝔱 = ℵ₁`, the space is limit point compact, being countably compact. -/
theorem limitPointCompact_of_towerNumber_eq (h : 𝔱 = Cardinal.aleph 1) :
    ∀ s : Set FranklinRajagopalanInitial, s.Infinite → ∃ x, AccPt x (𝓟 s) :=
  have := countablyCompactSpace_of_towerNumber_eq h
  limitPointCompact_of_countablyCompactSpace

/-- If `𝔱 ≠ ℵ₁`, the space is not limit point compact: it is T₁, so it would be countably
compact. -/
theorem not_limitPointCompact_of_towerNumber_ne (h : 𝔱 ≠ Cardinal.aleph 1) :
    ¬∀ s : Set FranklinRajagopalanInitial, s.Infinite → ∃ x, AccPt x (𝓟 s) := fun hl ↦
  not_countablyCompactSpace_of_towerNumber_ne h (countablyCompactSpace_of_limitPointCompact hl)

/-- If `𝔱 = ℵ₁`, the space is pseudocompact, being countably compact. -/
theorem pseudocompactSpace_of_towerNumber_eq (h : 𝔱 = Cardinal.aleph 1) :
    PseudocompactSpace FranklinRajagopalanInitial :=
  have := countablyCompactSpace_of_towerNumber_eq h
  inferInstance

/-- If `𝔱 ≠ ℵ₁`, the space is not pseudocompact: it is normal, so it would be limit point
compact. -/
theorem not_pseudocompactSpace_of_towerNumber_ne (h : 𝔱 ≠ Cardinal.aleph 1) :
    ¬PseudocompactSpace FranklinRajagopalanInitial := fun _ ↦
  not_limitPointCompact_of_towerNumber_ne h limitPointCompact_of_normalSpace_of_pseudocompactSpace

end FranklinRajagopalanInitial

end TopologyByExample
