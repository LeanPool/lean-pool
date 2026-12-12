/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PathlessCone
public import LeanPool.TopologyByExample.Theorems.Category
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Slices, local properties, chains and cardinality of the pathless cone

Each positive height slice of the cone is a closed copy of the original space.
A compact apex neighbourhood contains such a slice, so weak local compactness
of the cone forces compactness of the space. The height map is continuous and,
for a nonempty space, surjective onto the lexicographic Hilbert cube, which fails
the countable chain condition. A continuous real function on the
space, multiplied by a height cut-off that vanishes near the apex, extends to
the cone. An isolated point gives an open copy of the positive heights, a
nonempty Baire space. Finally the cone over a space of at least continuum
cardinality has the cardinality of the space.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Cardinal

universe u

namespace TopologyByExample.PathlessCone

section Slices

variable {X : Type*}

/-- The top of the positive heights. -/
def topHeight : PathlessConeHeight := ⟨⊤, (bot_lt_top : (⊥ : LexicographicHilbertCube) < ⊤)⟩

/-- The copy of the space at a fixed positive height. -/
def slice (t : PathlessConeHeight) (x : X) : PathlessCone X := of (x, t)

/-- Each height slice is injective. -/
theorem slice_injective (t : PathlessConeHeight) : Function.Injective (slice (X := X) t) :=
  fun _ _ h ↦ congrArg Prod.fst (of_injective h)

variable [TopologicalSpace X]

/-- A height slice carries the original topology. -/
theorem isEmbedding_slice (t : PathlessConeHeight) : IsEmbedding (slice (X := X) t) :=
  isOpenEmbedding_of.isEmbedding.comp (isEmbedding_prodMkLeft _)

omit [TopologicalSpace X] in
/-- A height slice is exactly a height fibre. -/
theorem range_slice (t : PathlessConeHeight) :
    range (slice (X := X) t) = height ⁻¹' {t.val} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hz
    cases z with
    | none => exact absurd (show (⊥ : LexicographicHilbertCube) = t.val from hz) t.property.ne
    | some p =>
      obtain ⟨x, s⟩ := p
      have hs : s = t := Subtype.ext hz
      subst hs
      exact ⟨x, rfl⟩

/-- Height slices are closed copies of the original space. -/
theorem isClosedEmbedding_slice (t : PathlessConeHeight) :
    IsClosedEmbedding (slice (X := X) t) :=
  ⟨isEmbedding_slice t, by rw [range_slice]; exact isClosed_singleton.preimage continuous_height⟩

/-- First countability passes from the cone to the top-height copy of the space. -/
theorem firstCountableTopology_of [FirstCountableTopology (PathlessCone X)] :
    FirstCountableTopology X :=
  isEmbedding_base.firstCountableTopology

/-- A compact apex neighbourhood contains a closed height slice, so the space is compact. -/
theorem compactSpace_of_weaklyLocallyCompactSpace [WeaklyLocallyCompactSpace (PathlessCone X)] :
    CompactSpace X := by
  obtain ⟨N, hN, hNa⟩ := exists_compact_mem_nhds (apex : PathlessCone X)
  obtain ⟨ε, hε, hεN⟩ := exists_strip_subset hNa
  obtain ⟨t, ht, htε⟩ := exists_between hε
  let t' : PathlessConeHeight := ⟨t, ht⟩
  have hsub : range (slice (X := X) t') ⊆ N := by
    rintro _ ⟨x, rfl⟩
    exact hεN (show height (slice (X := X) t' x) < ε from htε)
  have hc : IsCompact (range (slice (X := X) t')) :=
    hN.of_isClosed_subset (isClosedEmbedding_slice t').isClosed_range hsub
  rw [← isCompact_univ_iff, (isEmbedding_slice t').isInducing.isCompact_iff, image_univ]
  exact hc

omit [TopologicalSpace X] in
/-- Over a nonempty space every height is attained. -/
theorem height_surjective [Nonempty X] :
    Function.Surjective (height : PathlessCone X → LexicographicHilbertCube) := by
  intro t
  rcases eq_or_ne t ⊥ with rfl | ht
  · exact ⟨apex, rfl⟩
  · exact ⟨of (Classical.arbitrary X, ⟨t, bot_lt_iff_ne_bot.2 ht⟩), rfl⟩

/-- The cone over a nonempty space fails the countable chain condition, since the height map
is a continuous surjection onto the lexicographic Hilbert cube, which fails it. -/
theorem not_countableChainCondition [Nonempty X] :
    ¬∀ S : Set (Set (PathlessCone X)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable :=
  not_countableChainCondition_of_surjective continuous_height height_surjective
    LexicographicHilbertCube.not_countableChainCondition

/-- Pseudocompactness passes from the cone to the space: a continuous real function on the
space, times a height cut-off vanishing near the apex, is continuous on the cone and agrees
with the function on the top-height copy. -/
theorem pseudocompactSpace_of [h : PseudocompactSpace (PathlessCone X)] :
    PseudocompactSpace X := by
  obtain ⟨a, ha, hatop⟩ := exists_between (bot_lt_top : (⊥ : LexicographicHilbertCube) < ⊤)
  obtain ⟨φ, hφa, hφtop, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_Iic : IsClosed (Iic a))
    (isClosed_singleton : IsClosed {(⊤ : LexicographicHilbertCube)})
    (disjoint_singleton_right.2 (not_le.2 hatop))
  refine ⟨fun f ↦ ?_⟩
  let F : PathlessCone X → ℝ := fun z ↦ match z with
    | none => 0
    | some p => f p.1 * φ p.2.val
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    cases z with
    | none =>
      change ContinuousAt F apex
      have h0 : (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 (apex : PathlessCone X)] F := by
        filter_upwards [strip_mem_nhds (X := X) ha] with z hz
        cases z with
        | none => rfl
        | some p =>
          change (0 : ℝ) = f p.1 * φ p.2.val
          rw [hφa (show p.2.val ∈ Iic a from le_of_lt hz), Pi.zero_apply, mul_zero]
      exact continuousAt_const.congr h0
    | some p =>
      have hc : Continuous (F ∘ of) := (f.continuous.comp continuous_fst).mul
        (φ.continuous.comp (continuous_subtype_val.comp continuous_snd))
      exact isOpenEmbedding_of.continuousAt_iff.1 hc.continuousAt
  have hsub : range f ⊆ range (⟨F, hF⟩ : C(PathlessCone X, ℝ)) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨base x, ?_⟩
    change f x * φ ⊤ = f x
    rw [hφtop (mem_singleton _), Pi.one_apply, mul_one]
  obtain ⟨h1, h2⟩ := h.bddAbove_and_bddBelow_range ⟨F, hF⟩
  exact ⟨h1.mono hsub, h2.mono hsub⟩

end Slices

section Category

variable {X : Type*} [TopologicalSpace X]

/-- Over an isolated point, the positive-height part of the radial segment (apex excluded) is
an open copy of the positive heights. -/
theorem isOpenEmbedding_positiveRadial {p : X} (hp : IsOpen ({p} : Set X)) :
    IsOpenEmbedding (fun t : PathlessConeHeight ↦ slice t p) := by
  have hm : IsOpenEmbedding (Prod.mk p : PathlessConeHeight → X × PathlessConeHeight) :=
    .of_continuous_injective_isOpenMap (continuous_const.prodMk continuous_id)
      (fun _ _ h ↦ congrArg Prod.snd h)
      (fun U hU ↦ by rw [← singleton_prod]; exact hp.prod hU)
  exact isOpenEmbedding_of.comp hm

/-- A cone over a space with an isolated point is of second category: the positive-height
radial segment over the isolated point is open, and it is a nonempty locally compact Hausdorff
space, hence a Baire space. -/
theorem not_isMeagre_univ_of_hasIsolatedPoint [HasIsolatedPoint X] :
    ¬IsMeagre (univ : Set (PathlessCone X)) := by
  obtain ⟨p, hp⟩ := HasIsolatedPoint.exists_isOpen_singleton (X := X)
  have hj := isOpenEmbedding_positiveRadial hp
  have : LocallyCompactSpace PathlessConeHeight := isOpen_Ioi.locallyCompactSpace
  have : Nonempty PathlessConeHeight := ⟨topHeight⟩
  exact fun hM ↦ not_isMeagre_univ_of_baireSpace (X := PathlessConeHeight)
    (hM.preimage_of_isOpenMap hj.continuous hj.isOpenMap)

end Category

section Cardinality

/-- A cone over a space of at least continuum cardinality has the cardinality of the space. -/
theorem cardinal_eq_of_continuum_le {X : Type u} (h : Cardinal.continuum.{u} ≤ #X) :
    #(PathlessCone X) = #X := by
  have hX : ℵ₀ ≤ #X := Cardinal.aleph0_le_continuum.trans h
  have hH : Cardinal.lift.{u} #PathlessConeHeight ≤ #X := by
    rw [← Cardinal.lift_continuum.{u, 0}] at h
    exact (Cardinal.lift_le.2 ((Cardinal.mk_subtype_le _).trans
      LexicographicHilbertCube.cardinality_continuum.le)).trans h
  refine le_antisymm ?_ (Cardinal.mk_le_of_injective (slice_injective topHeight))
  calc #(PathlessCone X)
      = #(X × PathlessConeHeight) + 1 := Cardinal.mk_option
    _ = #X * Cardinal.lift.{u} #PathlessConeHeight + 1 := by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero]
    _ ≤ #X * #X + #X := by
      gcongr
      exact Cardinal.one_le_aleph0.trans hX
    _ = #X := by rw [Cardinal.mul_eq_self hX, Cardinal.add_eq_self hX]

end Cardinality

end TopologyByExample.PathlessCone
