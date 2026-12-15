/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Regular

/-!
# The uniform-height cone

The positive part is the product with `(0,1]`. Neighbourhoods of the added apex
contain a strip of uniformly small positive height. This specifies the topology
directly for an arbitrary base space.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample

/-- The strictly positive part of the unit interval. -/
abbrev ConeHeight := ↥(Ioc (0 : ℝ) 1)

/-- A product of positive-height spines with one extra apex. -/
def UniformCone (X : Type*) : Type _ := Option (X × ConeHeight)

namespace UniformCone

variable {X : Type*}

/-- The common endpoint of the cone's spines. -/
def apex : UniformCone X := none

instance : Nonempty (UniformCone X) := ⟨apex⟩

/-- An ordinary point of positive height. -/
def of (p : X × ConeHeight) : UniformCone X := some p

/-- The height is zero at the apex. -/
def height : UniformCone X → ℝ
  | none => 0
  | some p => p.2.val

@[simp] theorem height_apex : height (apex : UniformCone X) = 0 := rfl

@[simp] theorem height_of (p : X × ConeHeight) : height (of p) = p.2.val := rfl

/-- The positive-part parametrization is injective. -/
theorem of_injective : Function.Injective (of : X × ConeHeight → UniformCone X) :=
  Option.some_injective _

/-- An ordinary point differs from the apex. -/
theorem of_ne_apex (p : X × ConeHeight) : of p ≠ apex := Option.some_ne_none p

variable [TopologicalSpace X]

instance : TopologicalSpace (UniformCone X) where
  IsOpen s := IsOpen ((of : X × ConeHeight → UniformCone X) ⁻¹' s) ∧
    (apex ∈ s → ∃ ε : ℝ, 0 < ε ∧ ∀ p : X × ConeHeight, p.2.val < ε → of p ∈ s)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ ⟨1, by norm_num, fun _ _ ↦ trivial⟩⟩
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
theorem isOpen_iff (s : Set (UniformCone X)) :
    IsOpen s ↔ IsOpen ((of : X × ConeHeight → UniformCone X) ⁻¹' s) ∧
      (apex ∈ s → ∃ ε : ℝ, 0 < ε ∧ ∀ p : X × ConeHeight, p.2.val < ε → of p ∈ s) := Iff.rfl

/-- The inclusion of the positive part is continuous. -/
theorem continuous_of : Continuous (of : X × ConeHeight → UniformCone X) :=
  continuous_def.mpr fun s hs ↦ (isOpen_iff s).mp hs |>.1

/-- An open set of the positive part is open in the cone. -/
theorem isOpen_image_of {U : Set (X × ConeHeight)} (hU : IsOpen U) : IsOpen (of '' U) := by
  apply (isOpen_iff _).mpr
  refine ⟨?_, ?_⟩
  · simpa only [of_injective.preimage_image] using hU
  · rintro ⟨p, _, hp⟩
    exact False.elim (of_ne_apex p hp)

/-- The positive part is an open subspace with its original product topology. -/
theorem isOpenEmbedding_of : IsOpenEmbedding (of : X × ConeHeight → UniformCone X) :=
  .of_continuous_injective_isOpenMap continuous_of of_injective (fun _ ↦ isOpen_image_of)

/-- The cone's real height function is continuous, including at the apex. -/
theorem continuous_height : Continuous (height : UniformCone X → ℝ) := by
  rw [continuous_def]
  intro U hU
  apply (isOpen_iff _).mpr
  refine ⟨?_, ?_⟩
  · exact hU.preimage (continuous_subtype_val.comp continuous_snd)
  · intro hzero
    change (0 : ℝ) ∈ U at hzero
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 hzero
    refine ⟨ε, hε, fun p hp ↦ hball ?_⟩
    simpa only [Metric.mem_ball, height_of, Real.dist_eq, sub_zero,
      abs_of_pos p.2.property.1] using hp

/-- Uniform strips are open neighbourhoods of the apex. -/
theorem strip_mem_nhds {ε : ℝ} (hε : 0 < ε) :
    {z : UniformCone X | height z < ε} ∈ 𝓝 apex :=
  (isOpen_lt continuous_height continuous_const).mem_nhds hε

/-- Every apex neighbourhood contains a uniform strip. -/
theorem exists_strip_subset {U : Set (UniformCone X)} (hU : U ∈ 𝓝 apex) :
    ∃ ε : ℝ, 0 < ε ∧ {z : UniformCone X | height z < ε} ⊆ U := by
  obtain ⟨V, hVU, hVo, ha⟩ := mem_nhds_iff.mp hU
  obtain ⟨ε, hε, hstrip⟩ := ((isOpen_iff V).mp hVo).2 ha
  refine ⟨ε, hε, fun z hz ↦ hVU ?_⟩
  cases z with
  | none => exact ha
  | some p => exact hstrip p hz

/-- The base space is placed at height one. -/
def base (x : X) : UniformCone X := of (x, ⟨1, by norm_num, le_rfl⟩)

/-- The height-one copy is continuous. -/
theorem continuous_base : Continuous (base : X → UniformCone X) :=
  continuous_of.comp (continuous_id.prodMk continuous_const)

/-- The height-one copy preserves the base topology. -/
theorem isEmbedding_base : IsEmbedding (base : X → UniformCone X) :=
  isOpenEmbedding_of.isEmbedding.comp (isEmbedding_prodMkLeft _)

omit [TopologicalSpace X] in
/-- The height-one copy is exactly the top height fiber. -/
theorem range_base : range (base : X → UniformCone X) = height ⁻¹' {1} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hz
    cases z with
    | none =>
      have he : (0 : ℝ) = 1 := hz
      norm_num at he
    | some p =>
      refine ⟨p.1, ?_⟩
      have he : p.2.val = 1 := hz
      have hp : p.2 = (⟨1, by norm_num, le_rfl⟩ : ConeHeight) := Subtype.ext he
      cases p with
      | mk x t =>
        dsimp only at hp
        subst t
        rfl

/-- The base is a closed subspace of the cone. -/
theorem isClosedEmbedding_base : IsClosedEmbedding (base : X → UniformCone X) :=
  ⟨isEmbedding_base, by rw [range_base]; exact isClosed_singleton.preimage continuous_height⟩

/-- Different positive and zero heights have disjoint open neighbourhoods. -/
theorem separate_apex (p : X × ConeHeight) :
    ∃ U V : Set (UniformCone X), IsOpen U ∧ IsOpen V ∧ apex ∈ U ∧ of p ∈ V ∧
      Disjoint U V := by
  let a := p.2.val / 2
  have ha : 0 < a := half_pos p.2.property.1
  refine ⟨{z | height z < a}, {z | a < height z},
    isOpen_lt continuous_height continuous_const,
    isOpen_lt continuous_const continuous_height, ha, half_lt_self p.2.property.1, ?_⟩
  exact disjoint_left.mpr fun z hx hy ↦
    lt_asymm (show height z < a from hx) (show a < height z from hy)

instance [T2Space X] : T2Space (UniformCone X) where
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

/-- A closed subset of the positive part stays closed if its heights are bounded away from zero. -/
theorem isClosed_image_of {K : Set (X × ConeHeight)} (hK : IsClosed K)
    {δ : ℝ} (hδ : 0 < δ) (hbound : ∀ p ∈ K, δ ≤ p.2.val) : IsClosed (of '' K) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  refine ⟨?_, fun _ ↦ ⟨δ, hδ, ?_⟩⟩
  · simpa only [preimage_compl, of_injective.preimage_image] using hK.isOpen_compl
  · intro p hp
    rintro ⟨q, hq, hqp⟩
    exact hp.not_ge (of_injective hqp ▸ hbound q hq)

instance [RegularSpace X] : RegularSpace (UniformCone X) := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro z U hU
  cases z with
  | none =>
    obtain ⟨ε, hε, hεU⟩ := exists_strip_subset hU
    refine ⟨{x | height x ≤ ε / 2}, ?_, isClosed_le continuous_height continuous_const, ?_⟩
    · exact mem_of_superset (strip_mem_nhds (X := X) (half_pos hε)) (fun x hx ↦
        (show height x ≤ ε / 2 from le_of_lt hx))
    · exact fun x hx ↦ hεU (lt_of_le_of_lt hx (half_lt_self hε))
  | some p =>
    have hpre : of ⁻¹' U ∈ 𝓝 p := (continuous_of.tendsto p).eventually hU
    obtain ⟨K, hKn, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset hpre
    let δ := p.2.val / 2
    have hδ : 0 < δ := half_pos p.2.property.1
    have hc : Continuous (fun q : X × ConeHeight ↦ q.2.val) :=
      continuous_subtype_val.comp continuous_snd
    let H := K ∩ {q : X × ConeHeight | δ ≤ q.2.val}
    have hHn : H ∈ 𝓝 p := inter_mem hKn
      (mem_of_superset ((isOpen_lt continuous_const hc).mem_nhds
        (half_lt_self p.2.property.1)) (fun _ hx ↦ hx.le))
    have hHc : IsClosed H := hKc.inter (isClosed_le continuous_const hc)
    refine ⟨of '' H, ?_, isClosed_image_of hHc hδ (fun _ h ↦ h.2), ?_⟩
    · change of '' H ∈ 𝓝 (of p)
      rw [← isOpenEmbedding_of.map_nhds_eq p]
      exact Filter.image_mem_map hHn
    · rintro _ ⟨q, hq, rfl⟩
      exact hKU hq.1

end UniformCone
end TopologyByExample
