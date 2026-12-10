/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Separation.Regular

/-!
# A uniform cone with pathless height

The height interval is the lexicographically ordered Hilbert cube. The positive
cylinder has its product topology; apex neighbourhoods contain a uniform initial strip.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample

/-- The strictly positive part of the lexicographic Hilbert cube. -/
abbrev PathlessConeHeight := ↥(Ioi (⊥ : LexicographicHilbertCube))

/-- A product of positive-height spines with one extra apex. -/
def PathlessCone (X : Type*) : Type _ := Option (X × PathlessConeHeight)

namespace PathlessCone

variable {X : Type*}

/-- The common endpoint of the cone's spines. -/
def apex : PathlessCone X := none

/-- An ordinary point of positive height. -/
def of (p : X × PathlessConeHeight) : PathlessCone X := some p

/-- The height is bottom at the apex. -/
def height : PathlessCone X → LexicographicHilbertCube
  | none => ⊥
  | some p => p.2.val

@[simp] theorem height_apex : height (apex : PathlessCone X) = ⊥ := rfl

@[simp] theorem height_of (p : X × PathlessConeHeight) : height (of p) = p.2.val := rfl

/-- The positive-part parametrization is injective. -/
theorem of_injective : Function.Injective (of : X × PathlessConeHeight → PathlessCone X) :=
  Option.some_injective _

/-- An ordinary point differs from the apex. -/
theorem of_ne_apex (p : X × PathlessConeHeight) : of p ≠ apex := Option.some_ne_none p

variable [TopologicalSpace X]

instance : TopologicalSpace (PathlessCone X) where
  IsOpen s := IsOpen ((of : X × PathlessConeHeight → PathlessCone X) ⁻¹' s) ∧
    (apex ∈ s → ∃ ε : LexicographicHilbertCube, ⊥ < ε ∧
      ∀ p : X × PathlessConeHeight, p.2.val < ε → of p ∈ s)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ ⟨⊤, bot_lt_top, fun _ _ ↦ trivial⟩⟩
  isOpen_inter := by
    rintro s t ⟨hs, hsa⟩ ⟨ht, hta⟩
    refine ⟨hs.inter ht, ?_⟩
    intro ha
    obtain ⟨ε, hε, hsε⟩ := hsa ha.1
    obtain ⟨δ, hδ, htδ⟩ := hta ha.2
    exact ⟨min ε δ, lt_min hε hδ, fun p hp ↦
      ⟨hsε p (hp.trans_le (min_le_left _ _)), htδ p (hp.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion (fun s hs ↦ (hS s hs).1)
    · rintro ⟨s, hs, ha⟩
      obtain ⟨ε, hε, hstrip⟩ := (hS s hs).2 ha
      exact ⟨ε, hε, fun p hp ↦ mem_sUnion_of_mem (hstrip p hp) hs⟩

/-- Open sets have an open trace and contain a uniform strip whenever they contain the apex. -/
theorem isOpen_iff (s : Set (PathlessCone X)) :
    IsOpen s ↔ IsOpen ((of : X × PathlessConeHeight → PathlessCone X) ⁻¹' s) ∧
      (apex ∈ s → ∃ ε : LexicographicHilbertCube, ⊥ < ε ∧
        ∀ p : X × PathlessConeHeight, p.2.val < ε → of p ∈ s) := Iff.rfl

/-- The inclusion of the positive part is continuous. -/
theorem continuous_of : Continuous (of : X × PathlessConeHeight → PathlessCone X) :=
  continuous_def.mpr fun s hs ↦ (isOpen_iff s).mp hs |>.1

/-- An open set of the positive part is open in the cone. -/
theorem isOpen_image_of {U : Set (X × PathlessConeHeight)} (hU : IsOpen U) : IsOpen (of '' U) := by
  apply (isOpen_iff _).mpr
  refine ⟨?_, ?_⟩
  · simpa only [of_injective.preimage_image] using hU
  · rintro ⟨p, _, hp⟩
    exact False.elim (of_ne_apex p hp)

/-- The positive part is an open subspace with its original product topology. -/
theorem isOpenEmbedding_of : IsOpenEmbedding (of : X × PathlessConeHeight → PathlessCone X) :=
  .of_continuous_injective_isOpenMap continuous_of of_injective (fun _ ↦ isOpen_image_of)

/-- The cone's height function is continuous, including at the apex. -/
theorem continuous_height : Continuous (height : PathlessCone X → LexicographicHilbertCube) := by
  rw [continuous_def]
  intro U hU
  apply (isOpen_iff _).mpr
  refine ⟨?_, ?_⟩
  · exact hU.preimage (continuous_subtype_val.comp continuous_snd)
  · intro hzero
    change (⊥ : LexicographicHilbertCube) ∈ U at hzero
    obtain ⟨ε, hε, hεU⟩ := (nhds_bot_basis (α := LexicographicHilbertCube)).mem_iff.mp
      (hU.mem_nhds hzero)
    exact ⟨ε, hε, fun p hp ↦ hεU hp⟩

/-- Uniform strips are open neighbourhoods of the apex. -/
theorem strip_mem_nhds {ε : LexicographicHilbertCube} (hε : ⊥ < ε) :
    {z : PathlessCone X | height z < ε} ∈ 𝓝 apex :=
  (isOpen_lt continuous_height continuous_const).mem_nhds hε

/-- Every apex neighbourhood contains a uniform strip. -/
theorem exists_strip_subset {U : Set (PathlessCone X)} (hU : U ∈ 𝓝 apex) :
    ∃ ε : LexicographicHilbertCube, ⊥ < ε ∧ {z : PathlessCone X | height z < ε} ⊆ U := by
  obtain ⟨V, hVU, hVo, ha⟩ := mem_nhds_iff.mp hU
  obtain ⟨ε, hε, hstrip⟩ := ((isOpen_iff V).mp hVo).2 ha
  refine ⟨ε, hε, fun z hz ↦ hVU ?_⟩
  cases z with
  | none => exact ha
  | some p => exact hstrip p hz

/-- The base space is placed at top height. -/
def base (x : X) : PathlessCone X :=
  of (x, ⟨⊤, show (⊥ : LexicographicHilbertCube) < ⊤ from bot_lt_top⟩)

/-- The top-height copy is continuous. -/
theorem continuous_base : Continuous (base : X → PathlessCone X) :=
  continuous_of.comp (continuous_id.prodMk continuous_const)

/-- The top-height copy preserves the base topology. -/
theorem isEmbedding_base : IsEmbedding (base : X → PathlessCone X) :=
  isOpenEmbedding_of.isEmbedding.comp (isEmbedding_prodMkLeft _)

omit [TopologicalSpace X] in
/-- The top-height copy is exactly the top height fibre. -/
theorem range_base : range (base : X → PathlessCone X) = height ⁻¹' {⊤} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hz
    cases z with
    | none =>
      exact (bot_ne_top (show (⊥ : LexicographicHilbertCube) = ⊤ from hz)).elim
    | some p =>
      refine ⟨p.1, ?_⟩
      have he : p.2.val = ⊤ := hz
      have hp : p.2 = (⟨⊤, show (⊥ : LexicographicHilbertCube) < ⊤ from bot_lt_top⟩ :
          PathlessConeHeight) := Subtype.ext he
      cases p with
      | mk x t =>
        dsimp only at hp
        subst t
        rfl

/-- The base is a closed subspace of the cone. -/
theorem isClosedEmbedding_base : IsClosedEmbedding (base : X → PathlessCone X) :=
  ⟨isEmbedding_base, by rw [range_base]; exact isClosed_singleton.preimage continuous_height⟩

/-- Different positive and bottom heights have disjoint open neighbourhoods. -/
theorem separate_apex (p : X × PathlessConeHeight) :
    ∃ U V : Set (PathlessCone X), IsOpen U ∧ IsOpen V ∧ apex ∈ U ∧ of p ∈ V ∧
      Disjoint U V := by
  obtain ⟨a, ha, hap⟩ := exists_between (show ⊥ < p.2.val from p.2.property)
  refine ⟨{z | height z < a}, {z | a < height z},
    isOpen_lt continuous_height continuous_const,
    isOpen_lt continuous_const continuous_height, ha, hap, ?_⟩
  exact disjoint_left.mpr fun z hx hy ↦
    lt_asymm (show height z < a from hx) (show a < height z from hy)

instance [T2Space X] : T2Space (PathlessCone X) where
  t2 x y hxy := by
    cases x with
    | none =>
      cases y with
      | none => exact False.elim (hxy rfl)
      | some q => exact separate_apex q
    | some p =>
      cases y with
      | none =>
        obtain ⟨U, V, hU, hV, ha, hp, hd⟩ := separate_apex p
        exact ⟨V, U, hV, hU, hp, ha, hd.symm⟩
      | some q =>
        obtain ⟨U, V, hU, hV, hp, hq, hd⟩ :=
          t2_separation (show p ≠ q from fun he ↦ hxy (congrArg of he))
        refine ⟨of '' U, of '' V, isOpen_image_of hU, isOpen_image_of hV,
          mem_image_of_mem of hp, mem_image_of_mem of hq, ?_⟩
        exact hd.image of_injective.injOn (subset_univ _) (subset_univ _)

/-- Closed cylinder subsets bounded away from bottom stay closed in the cone. -/
theorem isClosed_image_of {K : Set (X × PathlessConeHeight)} (hK : IsClosed K)
    {δ : LexicographicHilbertCube} (hδ : ⊥ < δ)
    (hbound : ∀ p ∈ K, δ ≤ p.2.val) : IsClosed (of '' K) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  refine ⟨?_, fun _ ↦ ⟨δ, hδ, ?_⟩⟩
  · simpa only [preimage_compl, of_injective.preimage_image] using hK.isOpen_compl
  · intro p hp
    rintro ⟨q, hq, hqp⟩
    exact hp.not_ge (of_injective hqp ▸ hbound q hq)

end PathlessCone
end TopologyByExample
