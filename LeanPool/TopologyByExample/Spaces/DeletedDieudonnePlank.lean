/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DeletedProduct
public import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Operators.Product

/-!
# The deleted Dieudonné plank

The *Dieudonné plank* is the product of the fortissimo space on `ω₁` (the countable ordinals, each
isolated, with a new point `p` whose neighbourhoods are the cocountable sets) and the convergent
sequence `[0, ω]`, modelled as `OnePoint ℕ`. The *deleted Dieudonné plank* is the plank with its
corner `(p, ∞)` removed, the subtype `DeletedDieudonnePlank`.

The points `(x, n)` with `x` a countable ordinal and `n` a natural number are isolated. A point
`(p, n)` of the right edge has the neighbourhoods of `p` in its row, and a point `(x, ∞)` of the
top edge those of `∞` in its column.

The space is zero-dimensional and scattered, as a subspace of a product of two zero-dimensional
scattered spaces. It is not normal and not countably paracompact, by the general argument for
deleted products
(`TopologyByExample.not_normalSpace_and_not_countablyParacompactSpace_compl_singleton_prod`).
Its rows are copies of the fortissimo space, which is not weakly locally compact, so neither is the
plank; it does not satisfy the countable chain condition, since it maps onto the fortissimo space.
A function taking the value `m` on the whole column of the `m`-th of countably many countable
ordinals, and `0` elsewhere, is continuous and unbounded, so the plank is not pseudocompact.

## Main statements

* `TopologyByExample.DeletedDieudonnePlank.zeroDimensionalSpace`,
  `TopologyByExample.DeletedDieudonnePlank.scatteredSpace`.
* `TopologyByExample.DeletedDieudonnePlank.not_normalSpace_and_not_countablyParacompactSpace`,
  `TopologyByExample.DeletedDieudonnePlank.not_normalSpace`,
  `TopologyByExample.DeletedDieudonnePlank.not_countablyParacompactSpace`.
* `TopologyByExample.DeletedDieudonnePlank.not_weaklyLocallyCompactSpace`.
* `TopologyByExample.DeletedDieudonnePlank.not_countableChainCondition`.
* `TopologyByExample.DeletedDieudonnePlank.not_sequentialSpace`,
  `TopologyByExample.DeletedDieudonnePlank.not_sequentiallyDiscreteSpace`.
* `TopologyByExample.DeletedDieudonnePlank.not_pseudocompactSpace`.

## References

* L. A. Steen and J. A. Seebach, *Counterexamples in Topology*, Example 89.

## Tags

Dieudonné plank, fortissimo space, normal, countably paracompact, pseudocompact

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology OnePoint Function

namespace TopologyByExample

/-- A map from a fortissimo space that takes the same value at the new point as at all but
countably many points of `X` is continuous: every set containing the new point and its value
contains all but countably many points. -/
theorem Fortissimo.continuous_of_countable {X T : Type*} [TopologicalSpace T]
    {g : Fortissimo X → T} (hg : {x : X | g x ≠ g Fortissimo.point}.Countable) : Continuous g := by
  refine continuous_def.2 fun s _ ↦ Fortissimo.isOpen_iff.2 fun hp ↦ hg.mono fun x hx ↦ ?_
  change g x ≠ g Fortissimo.point
  intro hx'
  exact hx (by rw [mem_preimage, mem_preimage, hx']; exact hp)

/-- The **deleted Dieudonné plank**: the product of the fortissimo space on `ω₁` with
`[0, ω] = OnePoint ℕ`, with its corner `(p, ∞)` removed, as a subspace. -/
abbrev DeletedDieudonnePlank : Type :=
  ↥({(Fortissimo.point, ∞)}ᶜ : Set (Fortissimo OmegaOne × OnePoint ℕ))

namespace DeletedDieudonnePlank

/-- The point `(z, n)` of the deleted plank, for `z` in the fortissimo space and a natural
number `n`. -/
def mkNat (z : Fortissimo OmegaOne) (n : ℕ) : DeletedDieudonnePlank :=
  ⟨(z, (n : OnePoint ℕ)), by simp⟩

/-- The point `(x, k)` of the deleted plank, for a countable ordinal `x` and `k ∈ [0, ω]`. -/
def mkSome (x : OmegaOne) (k : OnePoint ℕ) : DeletedDieudonnePlank :=
  ⟨((x : Fortissimo OmegaOne), k), by simp⟩

/-- Each row `z ↦ (z, n)` is continuous. -/
theorem continuous_mkNat (n : ℕ) : Continuous fun z ↦ mkNat z n :=
  (continuous_id.prodMk continuous_const).subtype_mk _

/-- Each column `k ↦ (x, k)`, for a countable ordinal `x`, is continuous. -/
theorem continuous_mkSome (x : OmegaOne) : Continuous (mkSome x) :=
  (continuous_const.prodMk continuous_id).subtype_mk _

/-- The deleted plank is nonempty. -/
instance : Nonempty DeletedDieudonnePlank := ⟨mkNat Fortissimo.point 0⟩

/-- The deleted plank is zero-dimensional, as a subspace of a product of two zero-dimensional
spaces. -/
instance zeroDimensionalSpace : ZeroDimensionalSpace DeletedDieudonnePlank :=
  zeroDimensionalSpace_of_isInducing Topology.IsInducing.subtypeVal

/-- The deleted plank is scattered, as a subspace of a product of two scattered spaces: the
fortissimo space on an uncountable set is almost discrete, and `[0, ω]` is a one-point
compactification of a discrete space. -/
theorem scatteredSpace : ScatteredSpace DeletedDieudonnePlank :=
  have : AlmostDiscreteSpace (Fortissimo OmegaOne) := Fortissimo.almostDiscreteSpace
  .of_injective Subtype.val_injective continuous_subtype_val

/-- **The deleted plank is neither normal nor countably paracompact**, by the general argument for
deleted products: countably many neighbourhoods of the new point of the fortissimo space have a
common point other than it, and the natural numbers form an injective sequence converging to
`∞` in `[0, ω]`. -/
theorem not_normalSpace_and_not_countablyParacompactSpace :
    ¬NormalSpace DeletedDieudonnePlank ∧ ¬CountablyParacompactSpace DeletedDieudonnePlank :=
  not_normalSpace_and_not_countablyParacompactSpace_compl_singleton_prod
    Fortissimo.exists_ne_point_forall_mem coe_injective (fun n ↦ coe_ne_infty n)
    TychonoffPlank.tendsto_coe_nat_infty

/-- **The deleted plank is not normal.** -/
theorem not_normalSpace : ¬NormalSpace DeletedDieudonnePlank :=
  not_normalSpace_and_not_countablyParacompactSpace.1

/-- **The deleted plank is not countably paracompact.** -/
theorem not_countablyParacompactSpace : ¬CountablyParacompactSpace DeletedDieudonnePlank :=
  not_normalSpace_and_not_countablyParacompactSpace.2

/-- The row of `0` is a closed embedding of the fortissimo space into the deleted plank. -/
theorem isClosedEmbedding_mkNat_zero : IsClosedEmbedding fun z ↦ mkNat z 0 := by
  refine ⟨IsEmbedding.of_comp (continuous_mkNat 0) (continuous_fst.comp continuous_subtype_val)
    IsEmbedding.id, ?_⟩
  have : range (fun z ↦ mkNat z 0) =
      {d : DeletedDieudonnePlank | d.val.2 = ((0 : ℕ) : OnePoint ℕ)} := by
    ext ⟨⟨z, k⟩, hp⟩
    simp only [mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw⟩
      cases hw
      rfl
    · rintro rfl
      exact ⟨z, rfl⟩
  rw [this]
  exact isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)

/-- The fortissimo space on an uncountable set is not weakly locally compact: a compact
neighbourhood of the new point would be finite, making the new point isolated. -/
theorem _root_.TopologyByExample.Fortissimo.not_weaklyLocallyCompactSpace {X : Type*}
    [Uncountable X] : ¬WeaklyLocallyCompactSpace (Fortissimo X) := by
  intro _
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (Fortissimo.point : Fortissimo X)
  have hfin : (K \ {Fortissimo.point}).Finite := (Fortissimo.isCompact_iff_finite.1 hK).sdiff
  have hn : ({Fortissimo.point} : Set (Fortissimo X)) ∈ 𝓝 Fortissimo.point := by
    refine mem_of_superset (inter_mem hKn (hfin.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl))
      fun z ⟨hzK, hz⟩ ↦ ?_
    by_contra hne
    exact hz ⟨hzK, hne⟩
  exact Fortissimo.not_isOpen_singleton_point (isOpen_singleton_iff_nhds_eq_pure _ |>.2
    (le_antisymm (le_pure_iff.2 hn) (pure_le_nhds _)))

/-- **The deleted plank is not weakly locally compact**: its row of `0` is a closed copy of the
fortissimo space, which is not weakly locally compact. -/
theorem not_weaklyLocallyCompactSpace : ¬WeaklyLocallyCompactSpace DeletedDieudonnePlank :=
  fun _ ↦ Fortissimo.not_weaklyLocallyCompactSpace (X := OmegaOne)
    isClosedEmbedding_mkNat_zero.weaklyLocallyCompactSpace

/-- **The deleted plank does not satisfy the countable chain condition**: its projection onto the
fortissimo space is a continuous surjection, and the fortissimo space on an uncountable set is
almost discrete and uncountable. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set DeletedDieudonnePlank), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := fun h ↦ by
  have : AlmostDiscreteSpace (Fortissimo OmegaOne) := Fortissimo.almostDiscreteSpace
  refine Fortissimo.not_countable (X := OmegaOne) (AlmostDiscreteSpace.countable ?_)
  exact ccc_of_continuous_surjective (continuous_fst.comp continuous_subtype_val)
    (fun z ↦ ⟨mkNat z 0, rfl⟩) h

/-- **The deleted plank is not sequentially discrete**: the points `(x, n)` converge to `(x, ∞)`
without reaching it. -/
theorem not_sequentiallyDiscreteSpace : ¬SequentiallyDiscreteSpace DeletedDieudonnePlank := by
  intro h
  have hT : Tendsto (fun n : ℕ ↦ mkSome ⊥ n) atTop (𝓝 (mkSome ⊥ ∞)) :=
    ((continuous_mkSome ⊥).tendsto ∞).comp TychonoffPlank.tendsto_coe_nat_infty
  obtain ⟨n, hn⟩ := (h.eventually_eq_of_tendsto _ _ hT).exists
  exact coe_ne_infty n (congrArg (fun p : DeletedDieudonnePlank ↦ p.val.2) hn)

/-- **The deleted plank is not sequential.** The set of points `(x, 0)` with `x` a countable
ordinal is sequentially closed, since a sequence converging in the fortissimo space is eventually
constant; but it is not closed, since `(p, 0)` is in its closure. -/
theorem not_sequentialSpace : ¬SequentialSpace DeletedDieudonnePlank := by
  intro _
  set S := range fun x : OmegaOne ↦ mkSome x (0 : ℕ)
  have hS : IsSeqClosed S := by
    intro u d hu hd
    choose y hy using hu
    have h2 : d.val.2 = ((0 : ℕ) : OnePoint ℕ) :=
      isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val) |>.mem_of_tendsto
        hd (Eventually.of_forall fun n ↦ by rw [← hy n]; rfl)
    have h1 := Fortissimo.tendsto_nhds_iff.1
      (((continuous_fst.comp continuous_subtype_val).tendsto d).comp hd)
    obtain ⟨n, hn⟩ := h1.exists
    refine ⟨y n, Subtype.ext (Prod.ext ?_ h2.symm)⟩
    simp only [Function.comp_apply] at hn
    rw [← hy n] at hn
    exact hn
  have hcl : mkNat Fortissimo.point 0 ∈ closure S := by
    have : (Fortissimo.point : Fortissimo OmegaOne) ∈
        closure (Fortissimo.some '' (univ : Set OmegaOne)) :=
      Fortissimo.point_mem_closure (not_countable_univ)
    exact map_mem_closure (f := fun z ↦ mkNat z 0) (continuous_mkNat 0) this
      (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)
  rw [hS.isClosed.closure_eq] at hcl
  obtain ⟨x, hx⟩ := hcl
  exact Fortissimo.some_ne_point x (congrArg (fun p : DeletedDieudonnePlank ↦ p.val.1) hx)

open Classical in
/-- A function on the fortissimo space on `ω₁` with countable support and unbounded values: it
takes the value `m` at the `m`-th of countably many distinct countable ordinals and `0`
elsewhere. -/
noncomputable def columnValue : Fortissimo OmegaOne → ℝ :=
  Fortissimo.rec (C := fun _ ↦ ℝ) 0 fun x ↦
    if x ∈ range (Infinite.natEmbedding OmegaOne) then
      ((invFun (Infinite.natEmbedding OmegaOne) x : ℕ) : ℝ)
    else 0

/-- `columnValue` vanishes at the new point. -/
theorem columnValue_point : columnValue Fortissimo.point = 0 :=
  rfl

/-- `columnValue` vanishes at the countable ordinals not chosen. -/
theorem columnValue_some_of_notMem {x : OmegaOne}
    (hx : x ∉ range (Infinite.natEmbedding OmegaOne)) : columnValue x = 0 := by
  classical
  change (if x ∈ range (Infinite.natEmbedding OmegaOne) then _ else _) = _
  simp [hx]

/-- `columnValue` is continuous: it vanishes at the new point and off a countable set. -/
theorem continuous_columnValue : Continuous columnValue := by
  refine Fortissimo.continuous_of_countable
    ((countable_range (Infinite.natEmbedding OmegaOne)).mono fun x hx ↦ ?_)
  by_contra h
  exact hx (by rw [columnValue_some_of_notMem h, columnValue_point])

/-- `columnValue` takes the value `m` at the `m`-th chosen countable ordinal. -/
theorem columnValue_some (m : ℕ) :
    columnValue (Infinite.natEmbedding OmegaOne m) = m := by
  classical
  have : invFun (Infinite.natEmbedding OmegaOne) (Infinite.natEmbedding OmegaOne m) = m :=
    leftInverse_invFun (Infinite.natEmbedding OmegaOne).injective m
  change (if _ ∈ range (Infinite.natEmbedding OmegaOne) then _ else _) = _
  simp [this]

/-- **The deleted plank is not pseudocompact**: the function equal to `m` on the column of the
`m`-th of countably many countable ordinals and `0` elsewhere is continuous and unbounded. -/
theorem not_pseudocompactSpace : ¬PseudocompactSpace DeletedDieudonnePlank := by
  intro h
  let f : C(DeletedDieudonnePlank, ℝ) :=
    ⟨fun d ↦ columnValue d.val.1, continuous_columnValue.comp
      (continuous_fst.comp continuous_subtype_val)⟩
  obtain ⟨b, hb⟩ := (h.bddAbove_and_bddBelow_range f).1
  obtain ⟨m, hm⟩ := exists_nat_gt b
  have := hb ⟨mkSome (Infinite.natEmbedding OmegaOne m) ∞, rfl⟩
  have hv : f (mkSome (Infinite.natEmbedding OmegaOne m) ∞) = m := columnValue_some m
  linarith

end DeletedDieudonnePlank

end TopologyByExample
