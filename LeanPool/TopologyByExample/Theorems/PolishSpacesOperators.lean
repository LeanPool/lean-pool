/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.OnePoint
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Operators.Product
import LeanPool.TopologyByExample.Operators.Sum
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Homotopy.Contractible

/-!
# Operator transfer theorems for Polish-space properties

This file proves transfer and obstruction theorems for the Polish-space study properties across
five topological operators:

* **Disjoint sum (`X ⊕ Y`)**: punctiformity, countable dispersion sets, nowhere local compactness,
  isolated points, rigidity, embeddability in `ℝ`, covering dimension (`CoveringDimLe`,
  `DimAtMostOneSpace`, `FiniteDimensionalSpace`), countable dimensionality, weak infinite
  dimensionality, invariant-summand criteria for `CountableDenseHomogeneousSpace`, `RigidSpace`,
  and `¬HomogeneousSpace`, and self-sum preservation of homogeneity, bihomogeneity, and group
  structure.
* **Product (`X × Y`)**: contractibility, nowhere local compactness, isolated points, homogeneity,
  bihomogeneity, group structure, rigidity, punctiformity, fixed-point property, embeddability in
  `ℝ` (including the non-totally-path-disconnected product obstruction), countable dimensionality,
  finite dimensionality, dimension at most one, weak infinite dimensionality, and positive
  covering-dimension transfers with discrete or compact zero-dimensional factors.
* **Countable power (`ℕ → X`)**: contractibility, homogeneity, bihomogeneity, group structure,
  nowhere local compactness, absence of isolated points, punctiformity, non-rigidity, and failure
  of the fixed-point property.
* **One-point compactification (`OnePoint X`)**: failure of nowhere local compactness, countable
  dispersion sets, countable dimensionality, and real-line embeddability for countable discrete
  spaces.
* **Uniform cone (`UniformCone X`)**: contractibility and non-rigidity.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.PolishSpaces

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Private helpers -/

/-- Any preconnected subset of `X ⊕ Y` lies entirely in one summand. -/
private theorem isPreconnected_sum_subset_inl_or_inr {s : Set (X ⊕ Y)} (hs : IsPreconnected s) :
    s ⊆ range Sum.inl ∨ s ⊆ range Sum.inr := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, ha, ha_not⟩ := not_subset.1 h1
  obtain ⟨b, hb, hb_not⟩ := not_subset.1 h2
  have ha_inr : a ∈ range Sum.inr := by
    cases a with
    | inl x => exact absurd ⟨x, rfl⟩ ha_not
    | inr y => exact ⟨y, rfl⟩
  have hb_inl : b ∈ range Sum.inl := by
    cases b with
    | inl x => exact ⟨x, rfl⟩
    | inr y => exact absurd ⟨y, rfl⟩ hb_not
  have hcov : s ⊆ range Sum.inl ∪ range Sum.inr := fun z _ ↦ by
    cases z with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩
  obtain ⟨z, _, ⟨x, hx⟩, ⟨y, hy⟩⟩ :=
    hs (range Sum.inl) (range Sum.inr) IsOpenEmbedding.inl.isOpen_range
      IsOpenEmbedding.inr.isOpen_range hcov ⟨b, hb, hb_inl⟩ ⟨a, ha, ha_inr⟩
  exact Sum.inl_ne_inr (hx.trans hy.symm)

/-- The preimage of a preconnected subset of `range Sum.inl` under `Sum.inl` is preconnected. -/
private theorem isPreconnected_preimage_inl {s : Set (X ⊕ Y)} (hs : IsPreconnected s)
    (hsub : s ⊆ range Sum.inl) : IsPreconnected (Sum.inl ⁻¹' s) := by
  intro U V hUo hVo hcov hU hV
  have hcov' : s ⊆ Sum.inl '' U ∪ Sum.inl '' V := by
    intro z hz
    obtain ⟨x, rfl⟩ := hsub hz
    rcases hcov hz with hxU | hxV
    · exact Or.inl ⟨x, hxU, rfl⟩
    · exact Or.inr ⟨x, hxV, rfl⟩
  obtain ⟨x, hx, hxU⟩ := hU
  obtain ⟨x', hx', hx'V⟩ := hV
  obtain ⟨z, hz, ⟨u, huU, hzu⟩, ⟨v, hvV, hzv⟩⟩ :=
    hs (Sum.inl '' U) (Sum.inl '' V) (IsOpenEmbedding.inl.isOpenMap U hUo)
      (IsOpenEmbedding.inl.isOpenMap V hVo) hcov'
      ⟨Sum.inl x, hx, x, hxU, rfl⟩ ⟨Sum.inl x', hx', x', hx'V, rfl⟩
  have huv : u = v := Sum.inl_injective (hzu.trans hzv.symm)
  exact ⟨u, show Sum.inl u ∈ s from hzu ▸ hz, huU, huv ▸ hvV⟩

/-- The preimage of a preconnected subset of `range Sum.inr` under `Sum.inr` is preconnected. -/
private theorem isPreconnected_preimage_inr {s : Set (X ⊕ Y)} (hs : IsPreconnected s)
    (hsub : s ⊆ range Sum.inr) : IsPreconnected (Sum.inr ⁻¹' s) := by
  intro U V hUo hVo hcov hU hV
  have hcov' : s ⊆ Sum.inr '' U ∪ Sum.inr '' V := by
    intro z hz
    obtain ⟨y, rfl⟩ := hsub hz
    rcases hcov hz with hyU | hyV
    · exact Or.inl ⟨y, hyU, rfl⟩
    · exact Or.inr ⟨y, hyV, rfl⟩
  obtain ⟨y, hy, hyU⟩ := hU
  obtain ⟨y', hy', hy'V⟩ := hV
  obtain ⟨z, hz, ⟨u, huU, hzu⟩, ⟨v, hvV, hzv⟩⟩ :=
    hs (Sum.inr '' U) (Sum.inr '' V) (IsOpenEmbedding.inr.isOpenMap U hUo)
      (IsOpenEmbedding.inr.isOpenMap V hVo) hcov'
      ⟨Sum.inr y, hy, y, hyU, rfl⟩ ⟨Sum.inr y', hy', y', hy'V, rfl⟩
  have huv : u = v := Sum.inr_injective (hzu.trans hzv.symm)
  exact ⟨u, show Sum.inr u ∈ s from hzu ▸ hz, huU, huv ▸ hvV⟩

/-- Countable dimensionality pulls back along any topological embedding. -/
private theorem countableDimensional_of_isEmbedding {f : X → Y} (hf : IsEmbedding f)
    [CountableDimensionalSpace Y] : CountableDimensionalSpace X := by
  obtain ⟨A, hAcov, hAzd⟩ := CountableDimensionalSpace.out (X := Y)
  refine ⟨fun n ↦ f ⁻¹' A n, ?_, fun n ↦ ?_⟩
  · rw [← preimage_iUnion, hAcov, preimage_univ]
  · have _ : ZeroDimensionalSpace (A n) := hAzd n
    let fn : (f ⁻¹' A n) → A n := fun x ↦ ⟨f x.val, x.property⟩
    have hfn : IsInducing fn := by
      rw [← IsInducing.subtypeVal.of_comp_iff]
      exact (hf.comp IsEmbedding.subtypeVal).isInducing
    exact zeroDimensionalSpace_of_isInducing hfn

/-- The map `t ↦ a + t / (2 * (1 + |t|))` embeds `ℝ` into `(a - 1/2, a + 1/2)`. -/
private def realIntervalMap (a t : ℝ) : ℝ := a + t / (2 * (1 + |t|))

private theorem realIntervalMap_mem_Ioo (a t : ℝ) :
    realIntervalMap a t ∈ Ioo (a - 1 / 2) (a + 1 / 2) := by
  have hpos : 0 < 2 * (1 + |t|) := by positivity
  have h1 : -1 / 2 < t / (2 * (1 + |t|)) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
    have := neg_abs_le t
    linarith
  have h2 : t / (2 * (1 + |t|)) < 1 / 2 := by
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    have := le_abs_self t
    linarith
  exact ⟨by dsimp [realIntervalMap]; linarith, by dsimp [realIntervalMap]; linarith⟩

private theorem isEmbedding_realIntervalMap (a : ℝ) : IsEmbedding (realIntervalMap a) := by
  let g : ℝ → ℝ := fun y ↦ (2 * (y - a)) / (1 - |2 * (y - a)|)
  have hcont : Continuous (realIntervalMap a) := by
    refine continuous_const.add (continuous_id.div ?_ fun t ↦ by positivity)
    exact continuous_const.mul (continuous_const.add continuous_abs)
  have hleft : LeftInverse g (realIntervalMap a) := fun t ↦ by
    have hpos : 0 < 1 + |t| := by positivity
    have hdiff : 2 * (realIntervalMap a t - a) = t / (1 + |t|) := by
      dsimp [realIntervalMap]
      field_simp [hpos.ne']
      ring
    dsimp only [g]
    rw [hdiff, abs_div, abs_of_pos hpos]
    have hden : 1 - |t| / (1 + |t|) = 1 / (1 + |t|) := by
      field_simp [hpos.ne']
      ring
    rw [hden]
    field_simp [hpos.ne']
  have hcont_g : ContinuousOn g (Ioo (a - 1 / 2) (a + 1 / 2)) := by
    refine ContinuousOn.div (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      (continuous_const.sub (continuous_const.mul
        (continuous_id.sub continuous_const)).abs).continuousOn ?_
    intro y hy
    have habs : |2 * (y - a)| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith
  refine (isEmbedding_iff _).2 ⟨⟨TopologicalSpace.ext_iff.2 fun U ↦ ?_⟩, hleft.injective⟩
  rw [isOpen_induced_iff]
  constructor
  · intro hUo
    let W : Set ℝ := Ioo (a - 1 / 2) (a + 1 / 2) ∩ g ⁻¹' U
    have hWo : IsOpen W := hcont_g.isOpen_inter_preimage isOpen_Ioo hUo
    refine ⟨W, hWo, ?_⟩
    ext t
    simp only [W, mem_preimage, mem_inter_iff, realIntervalMap_mem_Ioo, true_and, hleft t]
  · rintro ⟨V, hVo, rfl⟩
    exact hVo.preimage hcont

/-! ### Section A: Disjoint sum `X ⊕ Y` -/

/-- A disjoint sum is punctiform iff both summands are punctiform. -/
theorem sum_punctiform_iff :
    PunctiformSpace (X ⊕ Y) ↔ PunctiformSpace X ∧ PunctiformSpace Y := by
  constructor
  · intro _
    refine ⟨⟨fun K hKc hKconn ↦ ?_⟩, ⟨fun K hKc hKconn ↦ ?_⟩⟩
    · have hsub := PunctiformSpace.out (Sum.inl '' K : Set (X ⊕ Y))
        (hKc.image continuous_inl) (hKconn.image Sum.inl continuous_inl.continuousOn)
      intro x₁ hx₁ x₂ hx₂
      exact Sum.inl_injective (hsub ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩)
    · have hsub := PunctiformSpace.out (Sum.inr '' K : Set (X ⊕ Y))
        (hKc.image continuous_inr) (hKconn.image Sum.inr continuous_inr.continuousOn)
      intro y₁ hy₁ y₂ hy₂
      exact Sum.inr_injective (hsub ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩)
  · rintro ⟨_, _⟩
    refine ⟨fun K hKc hKconn ↦ ?_⟩
    rcases isPreconnected_sum_subset_inl_or_inr hKconn with hsub | hsub
    · have hpre_c : IsCompact (Sum.inl ⁻¹' K) := IsClosedEmbedding.inl.isCompact_preimage hKc
      have hpre_conn : IsPreconnected (Sum.inl ⁻¹' K) := isPreconnected_preimage_inl hKconn hsub
      have hss := PunctiformSpace.out _ hpre_c hpre_conn
      intro z₁ hz₁ z₂ hz₂
      obtain ⟨x₁, rfl⟩ := hsub hz₁
      obtain ⟨x₂, rfl⟩ := hsub hz₂
      exact congrArg Sum.inl (hss hz₁ hz₂)
    · have hpre_c : IsCompact (Sum.inr ⁻¹' K) := IsClosedEmbedding.inr.isCompact_preimage hKc
      have hpre_conn : IsPreconnected (Sum.inr ⁻¹' K) := isPreconnected_preimage_inr hKconn hsub
      have hss := PunctiformSpace.out _ hpre_c hpre_conn
      intro z₁ hz₁ z₂ hz₂
      obtain ⟨y₁, rfl⟩ := hsub hz₁
      obtain ⟨y₂, rfl⟩ := hsub hz₂
      exact congrArg Sum.inr (hss hz₁ hz₂)

/-- A disjoint sum has a countable dispersion set iff both summands do. -/
theorem sum_hasCountableDispersionSet_iff :
    HasCountableDispersionSet (X ⊕ Y) ↔
      HasCountableDispersionSet X ∧ HasCountableDispersionSet Y := by
  constructor
  · intro h
    obtain ⟨D, hDc, hDt⟩ := h.exists_set
    refine ⟨⟨Sum.inl ⁻¹' D, hDc.preimage Sum.inl_injective, ?_⟩,
      ⟨Sum.inr ⁻¹' D, hDc.preimage Sum.inr_injective, ?_⟩⟩
    · intro s hs hsc x₁ hx₁ x₂ hx₂
      have himg : Sum.inl '' s ⊆ Dᶜ := by rintro _ ⟨x, hx, rfl⟩; exact hs hx
      exact Sum.inl_injective
        (hDt _ himg (hsc.image Sum.inl continuous_inl.continuousOn) ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩)
    · intro s hs hsc y₁ hy₁ y₂ hy₂
      have himg : Sum.inr '' s ⊆ Dᶜ := by rintro _ ⟨y, hy, rfl⟩; exact hs hy
      exact Sum.inr_injective
        (hDt _ himg (hsc.image Sum.inr continuous_inr.continuousOn) ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩)
  · rintro ⟨hX, hY⟩
    obtain ⟨D₁, hD₁c, hD₁t⟩ := hX.exists_set
    obtain ⟨D₂, hD₂c, hD₂t⟩ := hY.exists_set
    refine ⟨Sum.inl '' D₁ ∪ Sum.inr '' D₂, (hD₁c.image _).union (hD₂c.image _), ?_⟩
    intro s hs hsc z₁ hz₁ z₂ hz₂
    rcases isPreconnected_sum_subset_inl_or_inr hsc with hsub | hsub
    · have hpre_sub : Sum.inl ⁻¹' s ⊆ D₁ᶜ := fun x hx hxD₁ ↦ hs hx (Or.inl ⟨x, hxD₁, rfl⟩)
      have hss := hD₁t _ hpre_sub (isPreconnected_preimage_inl hsc hsub)
      obtain ⟨x₁, rfl⟩ := hsub hz₁
      obtain ⟨x₂, rfl⟩ := hsub hz₂
      exact congrArg Sum.inl (hss hz₁ hz₂)
    · have hpre_sub : Sum.inr ⁻¹' s ⊆ D₂ᶜ := fun y hy hyD₂ ↦ hs hy (Or.inr ⟨y, hyD₂, rfl⟩)
      have hss := hD₂t _ hpre_sub (isPreconnected_preimage_inr hsc hsub)
      obtain ⟨y₁, rfl⟩ := hsub hz₁
      obtain ⟨y₂, rfl⟩ := hsub hz₂
      exact congrArg Sum.inr (hss hz₁ hz₂)

/-- A disjoint sum is nowhere locally compact iff both summands are nowhere locally compact. -/
theorem sum_nowhereLocallyCompact_iff :
    NowhereLocallyCompactSpace (X ⊕ Y) ↔
      NowhereLocallyCompactSpace X ∧ NowhereLocallyCompactSpace Y := by
  simp only [nowhereLocallyCompactSpace_iff_no_compact_nhds]
  constructor
  · intro h
    refine ⟨fun x ⟨K, hKn, hKc⟩ ↦ ?_, fun y ⟨K, hKn, hKc⟩ ↦ ?_⟩
    · refine h (Sum.inl x) ⟨Sum.inl '' K, ?_, hKc.image continuous_inl⟩
      rw [← IsOpenEmbedding.inl.map_nhds_eq x]
      exact image_mem_map hKn
    · refine h (Sum.inr y) ⟨Sum.inr '' K, ?_, hKc.image continuous_inr⟩
      rw [← IsOpenEmbedding.inr.map_nhds_eq y]
      exact image_mem_map hKn
  · rintro ⟨hX, hY⟩ z ⟨K, hKn, hKc⟩
    cases z with
    | inl x =>
      exact hX x ⟨Sum.inl ⁻¹' K, continuous_inl.continuousAt hKn,
        IsClosedEmbedding.inl.isCompact_preimage hKc⟩
    | inr y =>
      exact hY y ⟨Sum.inr ⁻¹' K, continuous_inr.continuousAt hKn,
        IsClosedEmbedding.inr.isCompact_preimage hKc⟩

/-- A disjoint sum has an isolated point iff at least one summand does. -/
theorem sum_hasIsolatedPoint_iff :
    HasIsolatedPoint (X ⊕ Y) ↔ HasIsolatedPoint X ∨ HasIsolatedPoint Y := by
  simp only [hasIsolatedPoint_iff]
  constructor
  · rintro ⟨z, hz⟩
    cases z with
    | inl x =>
      left
      refine ⟨x, ?_⟩
      have heq : ({x} : Set X) = Sum.inl ⁻¹' ({Sum.inl x} : Set (X ⊕ Y)) := by ext a; simp
      rw [heq]
      exact hz.preimage continuous_inl
    | inr y =>
      right
      refine ⟨y, ?_⟩
      have heq : ({y} : Set Y) = Sum.inr ⁻¹' ({Sum.inr y} : Set (X ⊕ Y)) := by ext b; simp
      rw [heq]
      exact hz.preimage continuous_inr
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · refine ⟨Sum.inl x, ?_⟩
      simpa [image_singleton] using IsOpenEmbedding.inl.isOpenMap {x} hx
    · refine ⟨Sum.inr y, ?_⟩
      simpa [image_singleton] using IsOpenEmbedding.inr.isOpenMap {y} hy

/-- If `X` is not rigid, then `X ⊕ Y` is not rigid. -/
theorem sum_not_rigid_of_left (h : ¬RigidSpace X) : ¬RigidSpace (X ⊕ Y) := by
  intro _
  apply h
  refine ⟨fun f ↦ ?_⟩
  have heq : f.sumCongr (Homeomorph.refl Y) = Homeomorph.refl (X ⊕ Y) := RigidSpace.out _
  ext x
  have h' := congrArg (fun g : X ⊕ Y ≃ₜ X ⊕ Y ↦ g (Sum.inl x)) heq
  exact Sum.inl_injective h'

/-- If `Y` is not rigid, then `X ⊕ Y` is not rigid. -/
theorem sum_not_rigid_of_right (h : ¬RigidSpace Y) : ¬RigidSpace (X ⊕ Y) := by
  intro _
  apply h
  refine ⟨fun f ↦ ?_⟩
  have heq : (Homeomorph.refl X).sumCongr f = Homeomorph.refl (X ⊕ Y) := RigidSpace.out _
  ext y
  have h' := congrArg (fun g : X ⊕ Y ≃ₜ X ⊕ Y ↦ g (Sum.inr y)) heq
  exact Sum.inr_injective h'

/-- A disjoint sum embeds in the real line iff both summands do. -/
theorem sum_embeddableInRealLine_iff :
    EmbeddableInRealLine (X ⊕ Y) ↔ EmbeddableInRealLine X ∧ EmbeddableInRealLine Y := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨⟨f ∘ Sum.inl, hf.comp IsEmbedding.inl⟩, ⟨f ∘ Sum.inr, hf.comp IsEmbedding.inr⟩⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    let e₁ : X → ℝ := realIntervalMap (1 / 2) ∘ f
    let e₂ : Y → ℝ := realIntervalMap (5 / 2) ∘ g
    have he₁ : IsEmbedding e₁ := (isEmbedding_realIntervalMap (1 / 2)).comp hf
    have he₂ : IsEmbedding e₂ := (isEmbedding_realIntervalMap (5 / 2)).comp hg
    have hr₁ : ∀ x : X, e₁ x ∈ Ioo (0 : ℝ) 1 := fun x ↦ by
      have hmem := realIntervalMap_mem_Ioo (1 / 2) (f x)
      exact ⟨by dsimp [e₁]; linarith [hmem.1], by dsimp [e₁]; linarith [hmem.2]⟩
    have hr₂ : ∀ y : Y, e₂ y ∈ Ioo (2 : ℝ) 3 := fun y ↦ by
      have hmem := realIntervalMap_mem_Ioo (5 / 2) (g y)
      exact ⟨by dsimp [e₂]; linarith [hmem.1], by dsimp [e₂]; linarith [hmem.2]⟩
    let h : X ⊕ Y → ℝ := Sum.elim e₁ e₂
    have hinj : Injective h := by
      intro z₁ z₂ hz
      cases z₁ with
      | inl x₁ =>
        cases z₂ with
        | inl x₂ => exact congrArg Sum.inl (he₁.injective hz)
        | inr y₂ =>
          have h1 := (hr₁ x₁).2
          have h2 := (hr₂ y₂).1
          dsimp [h] at hz
          linarith
      | inr y₁ =>
        cases z₂ with
        | inl x₂ =>
          have h1 := (hr₁ x₂).2
          have h2 := (hr₂ y₁).1
          dsimp [h] at hz
          linarith
        | inr y₂ => exact congrArg Sum.inr (he₂.injective hz)
    refine ⟨h, (isEmbedding_iff _).2 ⟨⟨TopologicalSpace.ext_iff.2 fun U ↦ ?_⟩, hinj⟩⟩
    rw [isOpen_induced_iff]
    constructor
    · intro hUo
      obtain ⟨V₁, hV₁o, hV₁eq⟩ := he₁.isInducing.isOpen_iff.1 (hUo.preimage continuous_inl)
      obtain ⟨V₂, hV₂o, hV₂eq⟩ := he₂.isInducing.isOpen_iff.1 (hUo.preimage continuous_inr)
      refine ⟨(V₁ ∩ Ioo 0 1) ∪ (V₂ ∩ Ioo 2 3),
        (hV₁o.inter isOpen_Ioo).union (hV₂o.inter isOpen_Ioo), ?_⟩
      ext z
      cases z with
      | inl x =>
        have hnot : e₁ x ∉ Ioo (2 : ℝ) 3 := fun h2 ↦ by linarith [(hr₁ x).2, h2.1]
        have hmem : e₁ x ∈ V₁ ↔ Sum.inl x ∈ U := by
          simpa only [mem_preimage] using Set.ext_iff.1 hV₁eq x
        simp [h, hr₁ x, hnot, hmem]
      | inr y =>
        have hnot : e₂ y ∉ Ioo (0 : ℝ) 1 := fun h1 ↦ by linarith [(hr₂ y).1, h1.2]
        have hmem : e₂ y ∈ V₂ ↔ Sum.inr y ∈ U := by
          simpa only [mem_preimage] using Set.ext_iff.1 hV₂eq y
        simp [h, hr₂ y, hnot, hmem]
    · rintro ⟨V, hVo, rfl⟩
      exact hVo.preimage (he₁.continuous.sumElim he₂.continuous)

/-- A disjoint sum has covering dimension at most `n` iff both summands do. -/
theorem sum_coveringDimLe_iff (n : ℕ) :
    CoveringDimLe (X ⊕ Y) n ↔ CoveringDimLe X n ∧ CoveringDimLe Y n := by
  constructor
  · intro h
    refine ⟨fun m U hUo hUcov ↦ ?_, fun m U hUo hUcov ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hXe : IsEmpty X := ⟨fun x ↦ by
          have : x ∈ (⋃ i : Fin 0, U i) := hUcov ▸ mem_univ x
          simp at this⟩
        exact coveringDimLe_of_isEmpty n 0 U hUo hUcov
      · let U' : Fin m → Set (X ⊕ Y) := fun i ↦ Sum.inl '' U i ∪ range Sum.inr
        have hU'o : ∀ i, IsOpen (U' i) := fun i ↦
          (IsOpenEmbedding.inl.isOpenMap _ (hUo i)).union IsOpenEmbedding.inr.isOpen_range
        have hU'cov : (⋃ i, U' i) = univ := by
          ext z
          simp only [mem_iUnion, mem_univ, iff_true, U']
          cases z with
          | inl x =>
            obtain ⟨i, hi⟩ := mem_iUnion.1 (hUcov ▸ mem_univ x)
            exact ⟨i, Or.inl ⟨x, hi, rfl⟩⟩
          | inr y => exact ⟨⟨0, hm⟩, Or.inr ⟨y, rfl⟩⟩
        obtain ⟨V', hV'o, hV'U', hV'cov, hV'ord⟩ := h m U' hU'o hU'cov
        refine ⟨fun i ↦ Sum.inl ⁻¹' V' i, fun i ↦ (hV'o i).preimage continuous_inl, ?_, ?_, ?_⟩
        · intro i x hx
          rcases hV'U' i hx with ⟨x', hx', hxx'⟩ | ⟨y, hy⟩
          · exact Sum.inl_injective hxx' ▸ hx'
          · exact absurd hy.symm Sum.inl_ne_inr
        · rw [← preimage_iUnion, hV'cov, preimage_univ]
        · intro x
          exact hV'ord (Sum.inl x)
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hYe : IsEmpty Y := ⟨fun y ↦ by
          have : y ∈ (⋃ i : Fin 0, U i) := hUcov ▸ mem_univ y
          simp at this⟩
        exact coveringDimLe_of_isEmpty n 0 U hUo hUcov
      · let U' : Fin m → Set (X ⊕ Y) := fun i ↦ range Sum.inl ∪ Sum.inr '' U i
        have hU'o : ∀ i, IsOpen (U' i) := fun i ↦
          IsOpenEmbedding.inl.isOpen_range.union (IsOpenEmbedding.inr.isOpenMap _ (hUo i))
        have hU'cov : (⋃ i, U' i) = univ := by
          ext z
          simp only [mem_iUnion, mem_univ, iff_true, U']
          cases z with
          | inl x => exact ⟨⟨0, hm⟩, Or.inl ⟨x, rfl⟩⟩
          | inr y =>
            obtain ⟨i, hi⟩ := mem_iUnion.1 (hUcov ▸ mem_univ y)
            exact ⟨i, Or.inr ⟨y, hi, rfl⟩⟩
        obtain ⟨V', hV'o, hV'U', hV'cov, hV'ord⟩ := h m U' hU'o hU'cov
        refine ⟨fun i ↦ Sum.inr ⁻¹' V' i, fun i ↦ (hV'o i).preimage continuous_inr, ?_, ?_, ?_⟩
        · intro i y hy
          rcases hV'U' i hy with ⟨x, hx⟩ | ⟨y', hy', hyy'⟩
          · exact absurd hx Sum.inl_ne_inr
          · exact Sum.inr_injective hyy' ▸ hy'
        · rw [← preimage_iUnion, hV'cov, preimage_univ]
        · intro y
          exact hV'ord (Sum.inr y)
  · rintro ⟨hX, hY⟩ m U hUo hUcov
    obtain ⟨V₁, hV₁o, hV₁U, hV₁cov, hV₁ord⟩ := hX m (fun i ↦ Sum.inl ⁻¹' U i)
      (fun i ↦ (hUo i).preimage continuous_inl) (by rw [← preimage_iUnion, hUcov, preimage_univ])
    obtain ⟨V₂, hV₂o, hV₂U, hV₂cov, hV₂ord⟩ := hY m (fun i ↦ Sum.inr ⁻¹' U i)
      (fun i ↦ (hUo i).preimage continuous_inr) (by rw [← preimage_iUnion, hUcov, preimage_univ])
    let V : Fin m → Set (X ⊕ Y) := fun i ↦ Sum.inl '' V₁ i ∪ Sum.inr '' V₂ i
    refine ⟨V, fun i ↦ (IsOpenEmbedding.inl.isOpenMap _ (hV₁o i)).union
      (IsOpenEmbedding.inr.isOpenMap _ (hV₂o i)), ?_, ?_, ?_⟩
    · rintro i z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact hV₁U i hx
      · exact hV₂U i hy
    · ext z
      simp only [mem_iUnion, mem_univ, iff_true, V]
      cases z with
      | inl x =>
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hV₁cov ▸ mem_univ x)
        exact ⟨i, Or.inl ⟨x, hi, rfl⟩⟩
      | inr y =>
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hV₂cov ▸ mem_univ y)
        exact ⟨i, Or.inr ⟨y, hi, rfl⟩⟩
    · intro z
      cases z with
      | inl x =>
        have heq : {i : Fin m | Sum.inl x ∈ V i} = {i : Fin m | x ∈ V₁ i} := by
          ext i; simp [V]
        rw [heq]
        exact hV₁ord x
      | inr y =>
        have heq : {i : Fin m | Sum.inr y ∈ V i} = {i : Fin m | y ∈ V₂ i} := by
          ext i; simp [V]
        rw [heq]
        exact hV₂ord y

/-- A disjoint sum has dimension at most one iff both summands do. -/
theorem sum_dimAtMostOne_iff :
    DimAtMostOneSpace (X ⊕ Y) ↔ DimAtMostOneSpace X ∧ DimAtMostOneSpace Y :=
  ⟨fun ⟨h⟩ ↦ let ⟨hX, hY⟩ := (sum_coveringDimLe_iff 1).1 h; ⟨⟨hX⟩, ⟨hY⟩⟩,
   fun ⟨⟨hX⟩, ⟨hY⟩⟩ ↦ ⟨(sum_coveringDimLe_iff 1).2 ⟨hX, hY⟩⟩⟩

/-- A disjoint sum is finite-dimensional iff both summands are finite-dimensional. -/
theorem sum_finiteDimensional_iff :
    FiniteDimensionalSpace (X ⊕ Y) ↔ FiniteDimensionalSpace X ∧ FiniteDimensionalSpace Y := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨hX, hY⟩ := (sum_coveringDimLe_iff n).1 hn
    exact ⟨⟨n, hX⟩, ⟨n, hY⟩⟩
  · rintro ⟨⟨n₁, hX⟩, ⟨n₂, hY⟩⟩
    refine ⟨max n₁ n₂, (sum_coveringDimLe_iff (max n₁ n₂)).2
      ⟨hX.mono (le_max_left _ _), hY.mono (le_max_right _ _)⟩⟩

/-- A disjoint sum is countable-dimensional iff both summands are countable-dimensional. -/
theorem sum_countableDimensional_iff :
    CountableDimensionalSpace (X ⊕ Y) ↔
      CountableDimensionalSpace X ∧ CountableDimensionalSpace Y := by
  constructor
  · intro _
    exact ⟨countableDimensional_of_isEmbedding (IsEmbedding.inl (Y := Y)),
      countableDimensional_of_isEmbedding (IsEmbedding.inr (X := X))⟩
  · rintro ⟨hX, hY⟩
    obtain ⟨A, hAcov, hAzd⟩ := hX.out
    obtain ⟨B, hBcov, hBzd⟩ := hY.out
    let C : ℕ → Set (X ⊕ Y) := fun n ↦
      if n % 2 = 0 then Sum.inl '' A (n / 2) else Sum.inr '' B (n / 2)
    refine ⟨C, ?_, fun n ↦ ?_⟩
    · ext z
      simp only [mem_iUnion, mem_univ, iff_true, C]
      cases z with
      | inl x =>
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hAcov ▸ mem_univ x)
        refine ⟨2 * k, ?_⟩
        have hmod : (2 * k) % 2 = 0 := by omega
        have hdiv : (2 * k) / 2 = k := by omega
        simp [hmod, hdiv, hk]
      | inr y =>
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hBcov ▸ mem_univ y)
        refine ⟨2 * k + 1, ?_⟩
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp [hdiv, hk]
    · by_cases heven : n % 2 = 0
      · have hCeq : C n = Sum.inl '' A (n / 2) := by simp [C, heven]
        have _ : ZeroDimensionalSpace (A (n / 2)) := hAzd (n / 2)
        have hpre : ∀ z : C n, ∃ x ∈ A (n / 2), Sum.inl x = z.val := fun z ↦ by
          have hz : z.val ∈ Sum.inl '' A (n / 2) := hCeq ▸ z.property
          exact hz
        let e : A (n / 2) ≃ₜ C n :=
          { toFun := fun x ↦ ⟨Sum.inl x.val, hCeq ▸ ⟨x.val, x.property, rfl⟩⟩
            invFun := fun z ↦ ⟨(hpre z).choose, (hpre z).choose_spec.1⟩
            left_inv := fun x ↦ Subtype.ext (Sum.inl_injective (hpre _).choose_spec.2)
            right_inv := fun z ↦ Subtype.ext (hpre z).choose_spec.2
            continuous_toFun := (continuous_inl.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := by
              rw [continuous_induced_rng]
              have hcomp : Sum.inl ∘ (fun z : C n ↦ (hpre z).choose) = Subtype.val := by
                funext z; exact (hpre z).choose_spec.2
              exact (IsEmbedding.inl.continuous_iff).2 (hcomp.symm ▸ continuous_subtype_val) }
        exact (Homeomorph.zeroDimensionalSpace_iff e).1 inferInstance
      · have hCeq : C n = Sum.inr '' B (n / 2) := by simp [C, heven]
        have _ : ZeroDimensionalSpace (B (n / 2)) := hBzd (n / 2)
        have hpre : ∀ z : C n, ∃ y ∈ B (n / 2), Sum.inr y = z.val := fun z ↦ by
          have hz : z.val ∈ Sum.inr '' B (n / 2) := hCeq ▸ z.property
          exact hz
        let e : B (n / 2) ≃ₜ C n :=
          { toFun := fun y ↦ ⟨Sum.inr y.val, hCeq ▸ ⟨y.val, y.property, rfl⟩⟩
            invFun := fun z ↦ ⟨(hpre z).choose, (hpre z).choose_spec.1⟩
            left_inv := fun y ↦ Subtype.ext (Sum.inr_injective (hpre _).choose_spec.2)
            right_inv := fun z ↦ Subtype.ext (hpre z).choose_spec.2
            continuous_toFun := (continuous_inr.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := by
              rw [continuous_induced_rng]
              have hcomp : Sum.inr ∘ (fun z : C n ↦ (hpre z).choose) = Subtype.val := by
                funext z; exact (hpre z).choose_spec.2
              exact (IsEmbedding.inr.continuous_iff).2 (hcomp.symm ▸ continuous_subtype_val) }
        exact (Homeomorph.zeroDimensionalSpace_iff e).1 inferInstance

/-- A disjoint sum is weakly infinite-dimensional iff both summands are. -/
theorem sum_weaklyInfiniteDimensional_iff :
    WeaklyInfiniteDimensionalSpace (X ⊕ Y) ↔
      WeaklyInfiniteDimensionalSpace X ∧ WeaklyInfiniteDimensionalSpace Y := by
  constructor
  · intro _
    refine ⟨⟨fun A B hAB ↦ ?_⟩, ⟨fun A B hAB ↦ ?_⟩⟩
    · have hAB' : ∀ n, IsClosed (Sum.inl '' A n : Set (X ⊕ Y)) ∧
          IsClosed (Sum.inl '' B n : Set (X ⊕ Y)) ∧
          Disjoint (Sum.inl '' A n : Set (X ⊕ Y)) (Sum.inl '' B n : Set (X ⊕ Y)) := fun n ↦
        ⟨IsClosedEmbedding.inl.isClosedMap _ (hAB n).1,
         IsClosedEmbedding.inl.isClosedMap _ (hAB n).2.1,
         disjoint_image_of_injective Sum.inl_injective (hAB n).2.2⟩
      obtain ⟨L, hLpart, hLempty⟩ := WeaklyInfiniteDimensionalSpace.out _ _ hAB'
      refine ⟨fun n ↦ Sum.inl ⁻¹' L n, fun n ↦ ?_, by rw [← preimage_iInter, hLempty]; rfl⟩
      obtain ⟨hLc, U, V, hUo, hVo, hUV, hAU, hBV, hUVL⟩ := hLpart n
      refine ⟨hLc.preimage continuous_inl, Sum.inl ⁻¹' U, Sum.inl ⁻¹' V,
        hUo.preimage continuous_inl, hVo.preimage continuous_inl, hUV.preimage Sum.inl,
        fun x hx ↦ hAU ⟨x, hx, rfl⟩, fun x hx ↦ hBV ⟨x, hx, rfl⟩, ?_⟩
      rw [← preimage_union, hUVL, preimage_compl]
    · have hAB' : ∀ n, IsClosed (Sum.inr '' A n : Set (X ⊕ Y)) ∧
          IsClosed (Sum.inr '' B n : Set (X ⊕ Y)) ∧
          Disjoint (Sum.inr '' A n : Set (X ⊕ Y)) (Sum.inr '' B n : Set (X ⊕ Y)) := fun n ↦
        ⟨IsClosedEmbedding.inr.isClosedMap _ (hAB n).1,
         IsClosedEmbedding.inr.isClosedMap _ (hAB n).2.1,
         disjoint_image_of_injective Sum.inr_injective (hAB n).2.2⟩
      obtain ⟨L, hLpart, hLempty⟩ := WeaklyInfiniteDimensionalSpace.out _ _ hAB'
      refine ⟨fun n ↦ Sum.inr ⁻¹' L n, fun n ↦ ?_, by rw [← preimage_iInter, hLempty]; rfl⟩
      obtain ⟨hLc, U, V, hUo, hVo, hUV, hAU, hBV, hUVL⟩ := hLpart n
      refine ⟨hLc.preimage continuous_inr, Sum.inr ⁻¹' U, Sum.inr ⁻¹' V,
        hUo.preimage continuous_inr, hVo.preimage continuous_inr, hUV.preimage Sum.inr,
        fun y hy ↦ hAU ⟨y, hy, rfl⟩, fun y hy ↦ hBV ⟨y, hy, rfl⟩, ?_⟩
      rw [← preimage_union, hUVL, preimage_compl]
  · rintro ⟨_, _⟩
    refine ⟨fun A B hAB ↦ ?_⟩
    have hAB₁ : ∀ n, IsClosed (Sum.inl ⁻¹' A n) ∧ IsClosed (Sum.inl ⁻¹' B n) ∧
        Disjoint (Sum.inl ⁻¹' A n) (Sum.inl ⁻¹' B n) := fun n ↦
      ⟨(hAB n).1.preimage continuous_inl, (hAB n).2.1.preimage continuous_inl,
       (hAB n).2.2.preimage Sum.inl⟩
    have hAB₂ : ∀ n, IsClosed (Sum.inr ⁻¹' A n) ∧ IsClosed (Sum.inr ⁻¹' B n) ∧
        Disjoint (Sum.inr ⁻¹' A n) (Sum.inr ⁻¹' B n) := fun n ↦
      ⟨(hAB n).1.preimage continuous_inr, (hAB n).2.1.preimage continuous_inr,
       (hAB n).2.2.preimage Sum.inr⟩
    obtain ⟨L₁, hL₁, hL₁e⟩ := WeaklyInfiniteDimensionalSpace.out _ _ hAB₁
    obtain ⟨L₂, hL₂, hL₂e⟩ := WeaklyInfiniteDimensionalSpace.out _ _ hAB₂
    refine ⟨fun n ↦ Sum.inl '' L₁ n ∪ Sum.inr '' L₂ n, fun n ↦ ?_, ?_⟩
    · obtain ⟨hL₁c, U₁, V₁, hU₁o, hV₁o, hUV₁, hAU₁, hBV₁, hUVL₁⟩ := hL₁ n
      obtain ⟨hL₂c, U₂, V₂, hU₂o, hV₂o, hUV₂, hAU₂, hBV₂, hUVL₂⟩ := hL₂ n
      refine ⟨(IsClosedEmbedding.inl.isClosedMap _ hL₁c).union
        (IsClosedEmbedding.inr.isClosedMap _ hL₂c),
        Sum.inl '' U₁ ∪ Sum.inr '' U₂, Sum.inl '' V₁ ∪ Sum.inr '' V₂,
        (IsOpenEmbedding.inl.isOpenMap _ hU₁o).union (IsOpenEmbedding.inr.isOpenMap _ hU₂o),
        (IsOpenEmbedding.inl.isOpenMap _ hV₁o).union (IsOpenEmbedding.inr.isOpenMap _ hV₂o),
        ?_, ?_, ?_, ?_⟩
      · refine Disjoint.union_left
          (Disjoint.union_right (disjoint_image_of_injective Sum.inl_injective hUV₁)
            (Set.disjoint_left.2 fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)))
          (Disjoint.union_right
            (Set.disjoint_left.2 fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h2.trans h1.symm))
            (disjoint_image_of_injective Sum.inr_injective hUV₂))
      · intro z hz
        cases z with
        | inl x => exact Or.inl ⟨x, hAU₁ hz, rfl⟩
        | inr y => exact Or.inr ⟨y, hAU₂ hz, rfl⟩
      · intro z hz
        cases z with
        | inl x => exact Or.inl ⟨x, hBV₁ hz, rfl⟩
        | inr y => exact Or.inr ⟨y, hBV₂ hz, rfl⟩
      · ext z
        cases z with
        | inl x =>
          have hmem : x ∈ U₁ ∪ V₁ ↔ x ∉ L₁ n := by
            simpa only [mem_compl_iff] using Set.ext_iff.1 hUVL₁ x
          simpa [mem_union, mem_compl_iff] using hmem
        | inr y =>
          have hmem : y ∈ U₂ ∪ V₂ ↔ y ∉ L₂ n := by
            simpa only [mem_compl_iff] using Set.ext_iff.1 hUVL₂ y
          simpa [mem_union, mem_compl_iff] using hmem
    · ext z
      simp only [mem_iInter, mem_union, mem_image, mem_empty_iff_false, iff_false, not_forall]
      cases z with
      | inl x =>
        have hnot : x ∉ ⋂ n, L₁ n := by rw [hL₁e]; exact notMem_empty x
        simp only [mem_iInter, not_forall] at hnot
        obtain ⟨n, hn⟩ := hnot
        exact ⟨n, by simp [hn]⟩
      | inr y =>
        have hnot : y ∉ ⋂ n, L₂ n := by rw [hL₂e]; exact notMem_empty y
        simp only [mem_iInter, not_forall] at hnot
        obtain ⟨n, hn⟩ := hnot
        exact ⟨n, by simp [hn]⟩

/-! #### Invariant-summand transfer laws on `X ⊕ Y` -/

/-- A disjoint sum of countable-dense-homogeneous spaces is countable dense homogeneous. -/
theorem sum_countableDenseHomogeneous [CountableDenseHomogeneousSpace X]
    [CountableDenseHomogeneousSpace Y] : CountableDenseHomogeneousSpace (X ⊕ Y) := by
  refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
  have hdense_inl : ∀ D : Set (X ⊕ Y), Dense D → Dense (Sum.inl ⁻¹' D) := fun D hD ↦ by
    rw [dense_iff_inter_open]
    intro U hUo ⟨x, hx⟩
    obtain ⟨z, ⟨x', hx', rfl⟩, hzD⟩ := hD.inter_open_nonempty (Sum.inl '' U)
      (IsOpenEmbedding.inl.isOpenMap _ hUo) ⟨Sum.inl x, x, hx, rfl⟩
    exact ⟨x', hx', hzD⟩
  have hdense_inr : ∀ D : Set (X ⊕ Y), Dense D → Dense (Sum.inr ⁻¹' D) := fun D hD ↦ by
    rw [dense_iff_inter_open]
    intro U hUo ⟨y, hy⟩
    obtain ⟨z, ⟨y', hy', rfl⟩, hzD⟩ := hD.inter_open_nonempty (Sum.inr '' U)
      (IsOpenEmbedding.inr.isOpenMap _ hUo) ⟨Sum.inr y, y, hy, rfl⟩
    exact ⟨y', hy', hzD⟩
  obtain ⟨hX, hhX⟩ := CountableDenseHomogeneousSpace.out (Sum.inl ⁻¹' D₁) (Sum.inl ⁻¹' D₂)
    (hD₁c.preimage Sum.inl_injective) (hdense_inl D₁ hD₁d)
    (hD₂c.preimage Sum.inl_injective) (hdense_inl D₂ hD₂d)
  obtain ⟨hY, hhY⟩ := CountableDenseHomogeneousSpace.out (Sum.inr ⁻¹' D₁) (Sum.inr ⁻¹' D₂)
    (hD₁c.preimage Sum.inr_injective) (hdense_inr D₁ hD₁d)
    (hD₂c.preimage Sum.inr_injective) (hdense_inr D₂ hD₂d)
  refine ⟨hX.sumCongr hY, ?_⟩
  ext z
  cases z with
  | inl x =>
    have hmem : x ∈ hX '' (Sum.inl ⁻¹' D₁) ↔ Sum.inl x ∈ D₂ := by
      simpa only [mem_preimage] using Set.ext_iff.1 hhX x
    simp only [mem_image, ← hmem]
    constructor
    · rintro ⟨w, hw, hw'⟩
      cases w with
      | inl a => exact ⟨a, hw, Sum.inl_injective hw'⟩
      | inr b => exact absurd hw' Sum.inr_ne_inl
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Sum.inl a, ha, rfl⟩
  | inr y =>
    have hmem : y ∈ hY '' (Sum.inr ⁻¹' D₁) ↔ Sum.inr y ∈ D₂ := by
      simpa only [mem_preimage] using Set.ext_iff.1 hhY y
    simp only [mem_image, ← hmem]
    constructor
    · rintro ⟨w, hw, hw'⟩
      cases w with
      | inl a => exact absurd hw' Sum.inl_ne_inr
      | inr b => exact ⟨b, hw, Sum.inr_injective hw'⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Sum.inr b, hb, rfl⟩

/-- Private helper: if every autohomeomorphism of `X ⊕ Y` preserves `range Sum.inl`, then each
autohomeomorphism splits as `hX.sumCongr hY`. -/
private theorem sum_homeomorph_splits
    (hpres : ∀ h : X ⊕ Y ≃ₜ X ⊕ Y, ∀ x : X, ∃ x' : X, h (Sum.inl x) = Sum.inl x')
    (h : X ⊕ Y ≃ₜ X ⊕ Y) :
    ∃ (hX : X ≃ₜ X) (hY : Y ≃ₜ Y), h = hX.sumCongr hY := by
  have hpres_inr : ∀ (g : X ⊕ Y ≃ₜ X ⊕ Y) (y : Y), ∃ y' : Y, g (Sum.inr y) = Sum.inr y' := by
    intro g y
    cases hgy : g (Sum.inr y) with
    | inl x =>
      obtain ⟨x', hx'⟩ := hpres g.symm x
      have hcontra : Sum.inr y = Sum.inl x' := by
        calc Sum.inr y = g.symm (g (Sum.inr y)) := (g.symm_apply_apply _).symm
          _ = g.symm (Sum.inl x) := by rw [hgy]
          _ = Sum.inl x' := hx'
      exact absurd hcontra.symm Sum.inl_ne_inr
    | inr y' => exact ⟨y', rfl⟩
  let fX : X → X := fun x ↦ (hpres h x).choose
  let gX : X → X := fun x ↦ (hpres h.symm x).choose
  have hfX : ∀ x, h (Sum.inl x) = Sum.inl (fX x) := fun x ↦ (hpres h x).choose_spec
  have hgX : ∀ x, h.symm (Sum.inl x) = Sum.inl (gX x) := fun x ↦ (hpres h.symm x).choose_spec
  let hX : X ≃ₜ X :=
    { toFun := fX
      invFun := gX
      left_inv := fun x ↦ Sum.inl_injective (by rw [← hgX, ← hfX, h.symm_apply_apply])
      right_inv := fun x ↦ Sum.inl_injective (by rw [← hfX, ← hgX, h.apply_symm_apply])
      continuous_toFun := by
        have hcomp : Sum.inl ∘ fX = h ∘ Sum.inl := funext fun x ↦ (hfX x).symm
        exact IsEmbedding.inl.continuous_iff.2 (hcomp.symm ▸ h.continuous.comp continuous_inl)
      continuous_invFun := by
        have hcomp : Sum.inl ∘ gX = h.symm ∘ Sum.inl := funext fun x ↦ (hgX x).symm
        exact IsEmbedding.inl.continuous_iff.2
          (hcomp.symm ▸ h.symm.continuous.comp continuous_inl) }
  let fY : Y → Y := fun y ↦ (hpres_inr h y).choose
  let gY : Y → Y := fun y ↦ (hpres_inr h.symm y).choose
  have hfY : ∀ y, h (Sum.inr y) = Sum.inr (fY y) := fun y ↦ (hpres_inr h y).choose_spec
  have hgY : ∀ y, h.symm (Sum.inr y) = Sum.inr (gY y) := fun y ↦ (hpres_inr h.symm y).choose_spec
  let hY : Y ≃ₜ Y :=
    { toFun := fY
      invFun := gY
      left_inv := fun y ↦ Sum.inr_injective (by rw [← hgY, ← hfY, h.symm_apply_apply])
      right_inv := fun y ↦ Sum.inr_injective (by rw [← hfY, ← hgY, h.apply_symm_apply])
      continuous_toFun := by
        have hcomp : Sum.inr ∘ fY = h ∘ Sum.inr := funext fun y ↦ (hfY y).symm
        exact IsEmbedding.inr.continuous_iff.2 (hcomp.symm ▸ h.continuous.comp continuous_inr)
      continuous_invFun := by
        have hcomp : Sum.inr ∘ gY = h.symm ∘ Sum.inr := funext fun y ↦ (hgY y).symm
        exact IsEmbedding.inr.continuous_iff.2
          (hcomp.symm ▸ h.symm.continuous.comp continuous_inr) }
  refine ⟨hX, hY, ?_⟩
  ext z
  cases z with
  | inl x => exact hfX x
  | inr y => exact hfY y

/-- Private helper: invariant-summand CDH transfer on separable summands. -/
private theorem sum_cdh_iff_of_preserves_inl [SeparableSpace X] [SeparableSpace Y]
    (hpres : ∀ h : X ⊕ Y ≃ₜ X ⊕ Y, ∀ x : X, ∃ x' : X, h (Sum.inl x) = Sum.inl x') :
    CountableDenseHomogeneousSpace (X ⊕ Y) ↔
      CountableDenseHomogeneousSpace X ∧ CountableDenseHomogeneousSpace Y := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ sum_countableDenseHomogeneous⟩
  · refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
    obtain ⟨E, hEc, hEd⟩ := exists_countable_dense Y
    have hdense_sum : ∀ D : Set X, Dense D → Dense (Sum.inl '' D ∪ Sum.inr '' E) := fun D hD ↦ by
      rw [dense_iff_inter_open]
      intro U hUo ⟨z, hz⟩
      cases z with
      | inl x =>
        obtain ⟨x', hx'U, hx'D⟩ := hD.inter_open_nonempty (Sum.inl ⁻¹' U)
          (hUo.preimage continuous_inl) ⟨x, hz⟩
        exact ⟨Sum.inl x', hx'U, Or.inl ⟨x', hx'D, rfl⟩⟩
      | inr y =>
        obtain ⟨y', hy'U, hy'E⟩ := hEd.inter_open_nonempty (Sum.inr ⁻¹' U)
          (hUo.preimage continuous_inr) ⟨y, hz⟩
        exact ⟨Sum.inr y', hy'U, Or.inr ⟨y', hy'E, rfl⟩⟩
    obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out
      (Sum.inl '' D₁ ∪ Sum.inr '' E) (Sum.inl '' D₂ ∪ Sum.inr '' E)
      ((hD₁c.image _).union (hEc.image _)) (hdense_sum D₁ hD₁d)
      ((hD₂c.image _).union (hEc.image _)) (hdense_sum D₂ hD₂d)
    obtain ⟨hX, hY, rfl⟩ := sum_homeomorph_splits hpres h
    refine ⟨hX, ?_⟩
    ext x
    have hmem : Sum.inl x ∈ (hX.sumCongr hY) '' (Sum.inl '' D₁ ∪ Sum.inr '' E) ↔
        Sum.inl x ∈ Sum.inl '' D₂ ∪ Sum.inr '' E :=
      Set.ext_iff.1 hh (Sum.inl x)
    simp only [mem_image, mem_union] at hmem ⊢
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases hmem.1 ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, rfl⟩ with ⟨b, hb, hba⟩ | ⟨y, _, hy⟩
      · exact Sum.inl_injective hba ▸ hb
      · exact absurd hy Sum.inr_ne_inl
    · intro hx
      obtain ⟨z, hz, hzx⟩ := hmem.2 (Or.inl ⟨x, hx, rfl⟩)
      rcases hz with ⟨a, ha, rfl⟩ | ⟨y, _, rfl⟩
      · exact ⟨a, ha, Sum.inl_injective hzx⟩
      · exact absurd hzx Sum.inr_ne_inl
  · refine ⟨fun E₁ E₂ hE₁c hE₁d hE₂c hE₂d ↦ ?_⟩
    obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
    have hdense_sum : ∀ E : Set Y, Dense E → Dense (Sum.inl '' D ∪ Sum.inr '' E) := fun E hE ↦ by
      rw [dense_iff_inter_open]
      intro U hUo ⟨z, hz⟩
      cases z with
      | inl x =>
        obtain ⟨x', hx'U, hx'D⟩ := hDd.inter_open_nonempty (Sum.inl ⁻¹' U)
          (hUo.preimage continuous_inl) ⟨x, hz⟩
        exact ⟨Sum.inl x', hx'U, Or.inl ⟨x', hx'D, rfl⟩⟩
      | inr y =>
        obtain ⟨y', hy'U, hy'E⟩ := hE.inter_open_nonempty (Sum.inr ⁻¹' U)
          (hUo.preimage continuous_inr) ⟨y, hz⟩
        exact ⟨Sum.inr y', hy'U, Or.inr ⟨y', hy'E, rfl⟩⟩
    obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out
      (Sum.inl '' D ∪ Sum.inr '' E₁) (Sum.inl '' D ∪ Sum.inr '' E₂)
      ((hDc.image _).union (hE₁c.image _)) (hdense_sum E₁ hE₁d)
      ((hDc.image _).union (hE₂c.image _)) (hdense_sum E₂ hE₂d)
    obtain ⟨hX, hY, rfl⟩ := sum_homeomorph_splits hpres h
    refine ⟨hY, ?_⟩
    ext y
    have hmem : Sum.inr y ∈ (hX.sumCongr hY) '' (Sum.inl '' D ∪ Sum.inr '' E₁) ↔
        Sum.inr y ∈ Sum.inl '' D ∪ Sum.inr '' E₂ :=
      Set.ext_iff.1 hh (Sum.inr y)
    simp only [mem_image, mem_union] at hmem ⊢
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases hmem.1 ⟨Sum.inr a, Or.inr ⟨a, ha, rfl⟩, rfl⟩ with ⟨x, _, hx⟩ | ⟨b, hb, hba⟩
      · exact absurd hx Sum.inl_ne_inr
      · exact Sum.inr_injective hba ▸ hb
    · intro hy
      obtain ⟨z, hz, hzy⟩ := hmem.2 (Or.inr ⟨y, hy, rfl⟩)
      rcases hz with ⟨x, _, rfl⟩ | ⟨a, ha, rfl⟩
      · exact absurd hzy Sum.inl_ne_inr
      · exact ⟨a, ha, Sum.inr_injective hzy⟩

/-- Private helper: invariant-summand rigidity transfer. -/
private theorem sum_rigid_iff_of_preserves_inl
    (hpres : ∀ h : X ⊕ Y ≃ₜ X ⊕ Y, ∀ x : X, ∃ x' : X, h (Sum.inl x) = Sum.inl x') :
    RigidSpace (X ⊕ Y) ↔ RigidSpace X ∧ RigidSpace Y := by
  constructor
  · intro h
    refine ⟨by_contra fun hX ↦ sum_not_rigid_of_left hX h,
      by_contra fun hY ↦ sum_not_rigid_of_right hY h⟩
  · rintro ⟨_, _⟩
    refine ⟨fun h ↦ ?_⟩
    obtain ⟨hX, hY, rfl⟩ := sum_homeomorph_splits hpres h
    rw [RigidSpace.out hX, RigidSpace.out hY]
    ext z
    cases z <;> rfl

/-- Private helper: invariant-summand non-homogeneity. -/
private theorem sum_not_homogeneous_of_preserves_inl [Nonempty X] [Nonempty Y]
    (hpres : ∀ h : X ⊕ Y ≃ₜ X ⊕ Y, ∀ x : X, ∃ x' : X, h (Sum.inl x) = Sum.inl x') :
    ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨h, hh⟩ := HomogeneousSpace.out (Sum.inl x) (Sum.inr y)
  obtain ⟨x', hx'⟩ := hpres h x
  exact Sum.inl_ne_inr (hx'.symm.trans hh)

/-- Private helper: every autohomeomorphism of `X ⊕ Y` preserves `range Sum.inl` when `X` is
discrete and `Y` has no isolated points. -/
private theorem preserves_inl_of_discrete_noIsolatedPoint [DiscreteTopology X]
    (hY : ¬HasIsolatedPoint Y) (h : X ⊕ Y ≃ₜ X ⊕ Y) (x : X) :
    ∃ x' : X, h (Sum.inl x) = Sum.inl x' := by
  have hopen : IsOpen ({h (Sum.inl x)} : Set (X ⊕ Y)) := by
    have hinl : IsOpen ({Sum.inl x} : Set (X ⊕ Y)) := by
      simpa [image_singleton] using IsOpenEmbedding.inl.isOpenMap {x} (isOpen_discrete _)
    simpa [image_singleton] using h.isOpenMap _ hinl
  cases hx : h (Sum.inl x) with
  | inl x' => exact ⟨x', rfl⟩
  | inr y =>
    exfalso
    rw [hx] at hopen
    have hy : IsOpen ({y} : Set Y) := by
      have heq : ({y} : Set Y) = Sum.inr ⁻¹' ({Sum.inr y} : Set (X ⊕ Y)) := by ext b; simp
      rw [heq]
      exact hopen.preimage continuous_inr
    exact hY ⟨y, hy⟩

/-- CDH transfer for a discrete separable summand plus a separable summand with no isolated
points. -/
theorem sum_cdh_iff_of_discrete_noIsolatedPoint [SeparableSpace X] [SeparableSpace Y]
    [DiscreteTopology X] (hY : ¬HasIsolatedPoint Y) :
    CountableDenseHomogeneousSpace (X ⊕ Y) ↔
      CountableDenseHomogeneousSpace X ∧ CountableDenseHomogeneousSpace Y :=
  sum_cdh_iff_of_preserves_inl (preserves_inl_of_discrete_noIsolatedPoint hY)

/-- Rigidity transfer for a discrete summand plus a summand with no isolated points. -/
theorem sum_rigid_iff_of_discrete_noIsolatedPoint [DiscreteTopology X] (hY : ¬HasIsolatedPoint Y) :
    RigidSpace (X ⊕ Y) ↔ RigidSpace X ∧ RigidSpace Y :=
  sum_rigid_iff_of_preserves_inl (preserves_inl_of_discrete_noIsolatedPoint hY)

/-- A disjoint sum of a nonempty discrete space and a nonempty crowded space is not homogeneous. -/
theorem sum_not_homogeneous_of_discrete_noIsolatedPoint [Nonempty X] [Nonempty Y]
    [DiscreteTopology X] (hY : ¬HasIsolatedPoint Y) : ¬HomogeneousSpace (X ⊕ Y) :=
  sum_not_homogeneous_of_preserves_inl (preserves_inl_of_discrete_noIsolatedPoint hY)

/-- Private helper: every autohomeomorphism of `X ⊕ Y` preserves `range Sum.inl` when `X` is
locally compact and `Y` is nowhere locally compact. -/
private theorem preserves_inl_of_locallyCompact_nowhereLocallyCompact [LocallyCompactSpace X]
    [NowhereLocallyCompactSpace Y] (h : X ⊕ Y ≃ₜ X ⊕ Y) (x : X) :
    ∃ x' : X, h (Sum.inl x) = Sum.inl x' := by
  obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds x
  have hK1_nhds : Sum.inl '' K ∈ 𝓝 (Sum.inl x : X ⊕ Y) := by
    rw [← IsOpenEmbedding.inl.map_nhds_eq x]
    exact image_mem_map hKn
  have hK2_nhds : h '' (Sum.inl '' K) ∈ 𝓝 (h (Sum.inl x)) := by
    rw [← h.map_nhds_eq (Sum.inl x)]
    exact image_mem_map hK1_nhds
  have hK2_cmp : IsCompact (h '' (Sum.inl '' K)) := (hKc.image continuous_inl).image h.continuous
  cases hx : h (Sum.inl x) with
  | inl x' => exact ⟨x', rfl⟩
  | inr y =>
    exfalso
    rw [hx] at hK2_nhds
    exact (nowhereLocallyCompactSpace_iff_no_compact_nhds.1 inferInstance) y
      ⟨Sum.inr ⁻¹' (h '' (Sum.inl '' K)), continuous_inr.continuousAt hK2_nhds,
       IsClosedEmbedding.inr.isCompact_preimage hK2_cmp⟩

/-- CDH transfer for a locally compact separable summand plus a nowhere locally compact separable
summand. -/
theorem sum_cdh_iff_of_locallyCompact_nowhereLocallyCompact [SeparableSpace X] [SeparableSpace Y]
    [LocallyCompactSpace X] [NowhereLocallyCompactSpace Y] :
    CountableDenseHomogeneousSpace (X ⊕ Y) ↔
      CountableDenseHomogeneousSpace X ∧ CountableDenseHomogeneousSpace Y :=
  sum_cdh_iff_of_preserves_inl preserves_inl_of_locallyCompact_nowhereLocallyCompact

/-- Rigidity transfer for a locally compact summand plus a nowhere locally compact summand. -/
theorem sum_rigid_iff_of_locallyCompact_nowhereLocallyCompact [LocallyCompactSpace X]
    [NowhereLocallyCompactSpace Y] :
    RigidSpace (X ⊕ Y) ↔ RigidSpace X ∧ RigidSpace Y :=
  sum_rigid_iff_of_preserves_inl preserves_inl_of_locallyCompact_nowhereLocallyCompact

/-- A disjoint sum of a nonempty locally compact space and a nonempty nowhere locally compact
space is not homogeneous. -/
theorem sum_not_homogeneous_of_locallyCompact_nowhereLocallyCompact [Nonempty X] [Nonempty Y]
    [LocallyCompactSpace X] [NowhereLocallyCompactSpace Y] : ¬HomogeneousSpace (X ⊕ Y) :=
  sum_not_homogeneous_of_preserves_inl preserves_inl_of_locallyCompact_nowhereLocallyCompact

/-- Private helper: every autohomeomorphism of `X ⊕ Y` preserves `range Sum.inl` when `X` is
connected and nontrivial and `Y` is totally disconnected. -/
private theorem preserves_inl_of_connected_nontrivial_totallyDisconnected [PreconnectedSpace X]
    [Nontrivial X] [TotallyDisconnectedSpace Y] (h : X ⊕ Y ≃ₜ X ⊕ Y) (x : X) :
    ∃ x' : X, h (Sum.inl x) = Sum.inl x' := by
  have hconn : IsPreconnected (h '' range Sum.inl) :=
    (isPreconnected_range continuous_inl).image h h.continuous.continuousOn
  rcases isPreconnected_sum_subset_inl_or_inr hconn with hsub | hsub
  · obtain ⟨x', hx'⟩ := hsub ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩
    exact ⟨x', hx'.symm⟩
  · exfalso
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    have hpre_conn : IsPreconnected (Sum.inr ⁻¹' (h '' range Sum.inl)) :=
      isPreconnected_preimage_inr hconn hsub
    have hss := TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hpre_conn
    obtain ⟨ya, hya⟩ := hsub ⟨Sum.inl a, ⟨a, rfl⟩, rfl⟩
    obtain ⟨yb, hyb⟩ := hsub ⟨Sum.inl b, ⟨b, rfl⟩, rfl⟩
    have ha_mem : ya ∈ Sum.inr ⁻¹' (h '' range Sum.inl) := by
      rw [mem_preimage, hya]; exact ⟨Sum.inl a, ⟨a, rfl⟩, rfl⟩
    have hb_mem : yb ∈ Sum.inr ⁻¹' (h '' range Sum.inl) := by
      rw [mem_preimage, hyb]; exact ⟨Sum.inl b, ⟨b, rfl⟩, rfl⟩
    have hyab : ya = yb := hss ha_mem hb_mem
    have hfab : h (Sum.inl a) = h (Sum.inl b) := hya.symm.trans ((congrArg Sum.inr hyab).trans hyb)
    exact hab (Sum.inl_injective (h.injective hfab))

/-- CDH transfer for a connected nontrivial separable summand plus a totally disconnected separable
summand. -/
theorem sum_cdh_iff_of_connected_nontrivial_totallyDisconnected [SeparableSpace X]
    [SeparableSpace Y] [PreconnectedSpace X] [Nontrivial X] [TotallyDisconnectedSpace Y] :
    CountableDenseHomogeneousSpace (X ⊕ Y) ↔
      CountableDenseHomogeneousSpace X ∧ CountableDenseHomogeneousSpace Y :=
  sum_cdh_iff_of_preserves_inl preserves_inl_of_connected_nontrivial_totallyDisconnected

/-- Rigidity transfer for a connected nontrivial summand plus a totally disconnected summand. -/
theorem sum_rigid_iff_of_connected_nontrivial_totallyDisconnected [PreconnectedSpace X]
    [Nontrivial X] [TotallyDisconnectedSpace Y] :
    RigidSpace (X ⊕ Y) ↔ RigidSpace X ∧ RigidSpace Y :=
  sum_rigid_iff_of_preserves_inl preserves_inl_of_connected_nontrivial_totallyDisconnected

/-- A disjoint sum of a connected nontrivial space and a nonempty totally disconnected space is
not homogeneous. -/
theorem sum_not_homogeneous_of_connected_nontrivial_totallyDisconnected [PreconnectedSpace X]
    [Nontrivial X] [TotallyDisconnectedSpace Y] [Nonempty Y] : ¬HomogeneousSpace (X ⊕ Y) :=
  sum_not_homogeneous_of_preserves_inl preserves_inl_of_connected_nontrivial_totallyDisconnected

/-- If `X` has an isolated point and `Y` is not discrete, then `X ⊕ Y` is not homogeneous. -/
theorem sum_not_homogeneous_of_hasIsolatedPoint_not_discrete [HasIsolatedPoint X]
    (hY : ¬DiscreteTopology Y) : ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  have _ : HasIsolatedPoint (X ⊕ Y) := sum_hasIsolatedPoint_iff.2 (Or.inl inferInstance)
  have _ : DiscreteTopology (X ⊕ Y) := homogeneous_hasIsolatedPoint_discrete
  exact hY ((discreteTopology_sum_iff (X := X) (Y := Y)).1 inferInstance).2

/-- If `X` is not discrete and `Y` has an isolated point, then `X ⊕ Y` is not homogeneous. -/
theorem sum_not_homogeneous_of_not_discrete_hasIsolatedPoint (hX : ¬DiscreteTopology X)
    [HasIsolatedPoint Y] : ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  have _ : HasIsolatedPoint (X ⊕ Y) := sum_hasIsolatedPoint_iff.2 (Or.inr inferInstance)
  have _ : DiscreteTopology (X ⊕ Y) := homogeneous_hasIsolatedPoint_discrete
  exact hX ((discreteTopology_sum_iff (X := X) (Y := Y)).1 inferInstance).1

/-- If `X` is nonempty and locally connected while `Y` is not locally connected, then `X ⊕ Y` is
not homogeneous. -/
theorem sum_not_homogeneous_of_locallyConnected_not_locallyConnected [Nonempty X]
    [LocallyConnectedSpace X] (hY : ¬LocallyConnectedSpace Y) : ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  apply hY
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro y U hU
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨h, hh⟩ := HomogeneousSpace.out (Sum.inl x) (Sum.inr y)
  have hU' : Sum.inr '' U ∈ 𝓝 (Sum.inr y : X ⊕ Y) := by
    rw [← IsOpenEmbedding.inr.map_nhds_eq y]
    exact image_mem_map hU
  have hpre : Sum.inl ⁻¹' (h ⁻¹' (Sum.inr '' U)) ∈ 𝓝 x :=
    (h.continuous.comp continuous_inl).continuousAt
      (show Sum.inr '' U ∈ 𝓝 (h (Sum.inl x)) from hh.symm ▸ hU')
  obtain ⟨V, hVn, hVc, hVsub⟩ :=
    (locallyConnectedSpace_iff_connected_subsets.1 inferInstance) x _ hpre
  have hV'_nhds : h '' (Sum.inl '' V) ∈ 𝓝 (Sum.inr y : X ⊕ Y) := by
    rw [← hh, ← h.map_nhds_eq (Sum.inl x), ← IsOpenEmbedding.inl.map_nhds_eq x]
    exact image_mem_map (image_mem_map hVn)
  have hV'_sub : h '' (Sum.inl '' V) ⊆ Sum.inr '' U := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact hVsub ha
  have hV'_conn : IsPreconnected (h '' (Sum.inl '' V)) :=
    (hVc.image Sum.inl continuous_inl.continuousOn).image h h.continuous.continuousOn
  refine ⟨Sum.inr ⁻¹' (h '' (Sum.inl '' V)), continuous_inr.continuousAt hV'_nhds, ?_, ?_⟩
  · exact isPreconnected_preimage_inr hV'_conn (hV'_sub.trans (image_subset_range _ _))
  · intro b hb
    obtain ⟨u, huU, hub⟩ := hV'_sub hb
    exact Sum.inr_injective hub ▸ huU

/-- If `X` is not locally connected while `Y` is nonempty and locally connected, then `X ⊕ Y` is
not homogeneous. -/
theorem sum_not_homogeneous_of_not_locallyConnected_locallyConnected (hX : ¬LocallyConnectedSpace X)
    [Nonempty Y] [LocallyConnectedSpace Y] : ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  have _ : HomogeneousSpace (Y ⊕ X) :=
    (Homeomorph.homogeneousSpace_iff (Homeomorph.sumComm X Y)).1 inferInstance
  exact sum_not_homogeneous_of_locallyConnected_not_locallyConnected (X := Y) (Y := X) hX
    inferInstance

/-- The disjoint sum of a homogeneous space with itself is homogeneous. -/
theorem sum_homogeneous_of_homogeneous_self [HomogeneousSpace X] : HomogeneousSpace (X ⊕ X) := by
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  cases z₁ with
  | inl x₁ =>
    cases z₂ with
    | inl x₂ =>
      obtain ⟨h, hh⟩ := HomogeneousSpace.out x₁ x₂
      exact ⟨h.sumCongr (Homeomorph.refl X), congrArg Sum.inl hh⟩
    | inr x₂ =>
      obtain ⟨h, hh⟩ := HomogeneousSpace.out x₁ x₂
      exact ⟨(h.sumCongr (Homeomorph.refl X)).trans (Homeomorph.sumComm X X),
        congrArg Sum.inr hh⟩
  | inr x₁ =>
    cases z₂ with
    | inl x₂ =>
      obtain ⟨h, hh⟩ := HomogeneousSpace.out x₁ x₂
      exact ⟨(Homeomorph.sumComm X X).trans (h.sumCongr (Homeomorph.refl X)),
        congrArg Sum.inl hh⟩
    | inr x₂ =>
      obtain ⟨h, hh⟩ := HomogeneousSpace.out x₁ x₂
      exact ⟨(Homeomorph.refl X).sumCongr h, congrArg Sum.inr hh⟩

/-- The disjoint sum of a bihomogeneous space with itself is bihomogeneous. -/
theorem sum_bihomogeneous_of_bihomogeneous_self [BihomogeneousSpace X] :
    BihomogeneousSpace (X ⊕ X) := by
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  cases z₁ with
  | inl x₁ =>
    cases z₂ with
    | inl x₂ =>
      obtain ⟨h, h1, h2⟩ := BihomogeneousSpace.out x₁ x₂
      exact ⟨h.sumCongr (Homeomorph.refl X), congrArg Sum.inl h1, congrArg Sum.inl h2⟩
    | inr x₂ =>
      obtain ⟨h, h1, _⟩ := BihomogeneousSpace.out x₁ x₂
      refine ⟨(h.sumCongr h.symm).trans (Homeomorph.sumComm X X), congrArg Sum.inr h1, ?_⟩
      exact congrArg Sum.inl (h1 ▸ h.symm_apply_apply x₁)
  | inr x₁ =>
    cases z₂ with
    | inl x₂ =>
      obtain ⟨h, h1, _⟩ := BihomogeneousSpace.out x₂ x₁
      refine ⟨(h.sumCongr h.symm).trans (Homeomorph.sumComm X X), ?_, congrArg Sum.inr h1⟩
      exact congrArg Sum.inl (h1 ▸ h.symm_apply_apply x₂)
    | inr x₂ =>
      obtain ⟨h, h1, h2⟩ := BihomogeneousSpace.out x₁ x₂
      exact ⟨(Homeomorph.refl X).sumCongr h, congrArg Sum.inr h1, congrArg Sum.inr h2⟩

/-- If `X` admits a topological group structure, so does `X ⊕ X`. -/
theorem sum_admitsTopologicalGroupStructure_self [AdmitsTopologicalGroupStructure X] :
    AdmitsTopologicalGroupStructure (X ⊕ X) := by
  obtain ⟨gX, hgX⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  let _ : Group X := gX
  have _ : IsTopologicalGroup X := hgX
  let _ : Group Bool :=
    { mul := xor
      one := false
      inv := id
      mul_assoc := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl
      one_mul := fun a ↦ by cases a <;> rfl
      mul_one := fun a ↦ by cases a <;> rfl
      inv_mul_cancel := fun a ↦ by cases a <;> rfl }
  have _ : IsTopologicalGroup Bool :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have _ : AdmitsTopologicalGroupStructure (X × Bool) := ⟨inferInstance, inferInstance⟩
  let e : X × Bool ≃ₜ X ⊕ X :=
    { toFun := fun p ↦ if p.2 then Sum.inr p.1 else Sum.inl p.1
      invFun := Sum.elim (fun x ↦ (x, false)) (fun x ↦ (x, true))
      left_inv := fun ⟨x, b⟩ ↦ by cases b <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl
      continuous_toFun := by
        rw [continuous_def]
        intro U hUo
        have hpre : (fun p : X × Bool ↦ if p.2 then Sum.inr p.1 else Sum.inl p.1) ⁻¹' U =
            ((Sum.inl ⁻¹' U) ×ˢ {false}) ∪ ((Sum.inr ⁻¹' U) ×ˢ {true}) := by
          ext ⟨x, b⟩
          cases b <;> simp
        rw [hpre]
        exact ((hUo.preimage continuous_inl).prod (isOpen_discrete _)).union
          ((hUo.preimage continuous_inr).prod (isOpen_discrete _))
      continuous_invFun :=
        (continuous_id.prodMk continuous_const).sumElim (continuous_id.prodMk continuous_const) }
  exact (Homeomorph.admitsTopologicalGroupStructure_iff e).1 inferInstance

/-! ### Section B: Product `X × Y` -/

/-- A product `X × Y` is contractible iff both factors are contractible. -/
theorem prod_contractible_iff :
    ContractibleSpace (X × Y) ↔ ContractibleSpace X ∧ ContractibleSpace Y := by
  constructor
  · intro h
    simp only [contractible_iff_id_nullhomotopic] at h ⊢
    obtain ⟨⟨x₀, y₀⟩, ⟨H⟩⟩ := h
    refine ⟨⟨x₀, ⟨{
      toFun := fun p ↦ (H (p.1, (p.2, y₀))).1
      continuous_toFun := continuous_fst.comp (H.continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
      map_zero_left := fun x ↦ congrArg Prod.fst (H.map_zero_left (x, y₀))
      map_one_left := fun x ↦ congrArg Prod.fst (H.map_one_left (x, y₀)) }⟩⟩,
      ⟨y₀, ⟨{
      toFun := fun p ↦ (H (p.1, (x₀, p.2))).2
      continuous_toFun := continuous_snd.comp (H.continuous.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      map_zero_left := fun y ↦ congrArg Prod.snd (H.map_zero_left (x₀, y))
      map_one_left := fun y ↦ congrArg Prod.snd (H.map_one_left (x₀, y)) }⟩⟩⟩
  · rintro ⟨hX, hY⟩
    simp only [contractible_iff_id_nullhomotopic] at hX hY ⊢
    obtain ⟨x₀, ⟨HX⟩⟩ := hX
    obtain ⟨y₀, ⟨HY⟩⟩ := hY
    exact ⟨(x₀, y₀), ⟨{
      toFun := fun p ↦ (HX (p.1, p.2.1), HY (p.1, p.2.2))
      continuous_toFun :=
        (HX.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (HY.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      map_zero_left := fun ⟨x, y⟩ ↦ Prod.ext (HX.map_zero_left x) (HY.map_zero_left y)
      map_one_left := fun ⟨x, y⟩ ↦ Prod.ext (HX.map_one_left x) (HY.map_one_left y) }⟩⟩

/-- If `X` is nowhere locally compact, then `X × Y` is nowhere locally compact. -/
theorem prod_nowhereLocallyCompact_of_left [NowhereLocallyCompactSpace X] :
    NowhereLocallyCompactSpace (X × Y) := by
  rw [nowhereLocallyCompactSpace_iff_no_compact_nhds]
  rintro ⟨x, y⟩ ⟨K, hKn, hKc⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hKn
  obtain ⟨U, hUn, V, hVn, hUVK⟩ := hKn
  have hsub : U ⊆ Prod.fst '' K := fun u hu ↦ ⟨(u, y), hUVK ⟨hu, mem_of_mem_nhds hVn⟩, rfl⟩
  exact (nowhereLocallyCompactSpace_iff_no_compact_nhds.1 inferInstance) x
    ⟨Prod.fst '' K, Filter.mem_of_superset hUn hsub, hKc.image continuous_fst⟩

/-- If `Y` is nowhere locally compact, then `X × Y` is nowhere locally compact. -/
theorem prod_nowhereLocallyCompact_of_right [NowhereLocallyCompactSpace Y] :
    NowhereLocallyCompactSpace (X × Y) :=
  (Homeomorph.nowhereLocallyCompactSpace_iff (Homeomorph.prodComm X Y)).2
    prod_nowhereLocallyCompact_of_left

/-- If neither `X` nor `Y` is nowhere locally compact, then `X × Y` is not nowhere locally
compact. -/
theorem prod_not_nowhereLocallyCompact_of_not (hX : ¬NowhereLocallyCompactSpace X)
    (hY : ¬NowhereLocallyCompactSpace Y) : ¬NowhereLocallyCompactSpace (X × Y) := by
  rw [nowhereLocallyCompactSpace_iff_no_compact_nhds] at hX hY ⊢
  push Not at hX hY ⊢
  obtain ⟨x, K₁, hK₁n, hK₁c⟩ := hX
  obtain ⟨y, K₂, hK₂n, hK₂c⟩ := hY
  exact ⟨(x, y), K₁ ×ˢ K₂, prod_mem_nhds hK₁n hK₂n, hK₁c.prod hK₂c⟩

/-- A product has an isolated point iff both factors have an isolated point. -/
theorem prod_hasIsolatedPoint_iff :
    HasIsolatedPoint (X × Y) ↔ HasIsolatedPoint X ∧ HasIsolatedPoint Y := by
  simp only [hasIsolatedPoint_iff]
  constructor
  · rintro ⟨⟨x, y⟩, hxy⟩
    refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
    · have heq : ({x} : Set X) = (fun a : X ↦ (a, y)) ⁻¹' {(x, y)} := by ext a; simp
      rw [heq]
      exact hxy.preimage (continuous_id.prodMk continuous_const)
    · have heq : ({y} : Set Y) = (fun b : Y ↦ (x, b)) ⁻¹' {(x, y)} := by ext b; simp
      rw [heq]
      exact hxy.preimage (continuous_const.prodMk continuous_id)
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨(x, y), ?_⟩
    simpa [singleton_prod_singleton] using hx.prod hy

/-- The product of two homogeneous spaces is homogeneous. -/
theorem prod_homogeneous [HomogeneousSpace X] [HomogeneousSpace Y] : HomogeneousSpace (X × Y) := by
  refine ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ ?_⟩
  obtain ⟨hX, hhX⟩ := HomogeneousSpace.out x₁ x₂
  obtain ⟨hY, hhY⟩ := HomogeneousSpace.out y₁ y₂
  exact ⟨hX.prodCongr hY, Prod.ext hhX hhY⟩

/-- The product of two bihomogeneous spaces is bihomogeneous. -/
theorem prod_bihomogeneous [BihomogeneousSpace X] [BihomogeneousSpace Y] :
    BihomogeneousSpace (X × Y) := by
  refine ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ ?_⟩
  obtain ⟨hX, hhX1, hhX2⟩ := BihomogeneousSpace.out x₁ x₂
  obtain ⟨hY, hhY1, hhY2⟩ := BihomogeneousSpace.out y₁ y₂
  exact ⟨hX.prodCongr hY, Prod.ext hhX1 hhY1, Prod.ext hhX2 hhY2⟩

/-- The product of two spaces admitting topological group structures admits one. -/
theorem prod_admitsTopologicalGroupStructure [AdmitsTopologicalGroupStructure X]
    [AdmitsTopologicalGroupStructure Y] : AdmitsTopologicalGroupStructure (X × Y) := by
  obtain ⟨gX, hgX⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  obtain ⟨gY, hgY⟩ := AdmitsTopologicalGroupStructure.out (X := Y)
  let _ : Group X := gX
  let _ : Group Y := gY
  have _ : IsTopologicalGroup X := hgX
  have _ : IsTopologicalGroup Y := hgY
  exact ⟨inferInstance, inferInstance⟩

/-- If `Y` is nonempty and `X` is not rigid, then `X × Y` is not rigid. -/
theorem prod_not_rigid_of_left [Nonempty Y] (h : ¬RigidSpace X) : ¬RigidSpace (X × Y) := by
  intro _
  apply h
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have heq : f.prodCongr (Homeomorph.refl Y) = Homeomorph.refl (X × Y) := RigidSpace.out _
  ext x
  exact congrArg (fun g : X × Y ≃ₜ X × Y ↦ (g (x, y₀)).1) heq

/-- If `X` is nonempty and `Y` is not rigid, then `X × Y` is not rigid. -/
theorem prod_not_rigid_of_right [Nonempty X] (h : ¬RigidSpace Y) : ¬RigidSpace (X × Y) := by
  intro _
  have _ : RigidSpace (Y × X) := (Homeomorph.rigidSpace_iff (Homeomorph.prodComm X Y)).1
    inferInstance
  exact prod_not_rigid_of_left (X := Y) (Y := X) h inferInstance

/-- The product of two punctiform spaces is punctiform. -/
theorem prod_punctiform [PunctiformSpace X] [PunctiformSpace Y] : PunctiformSpace (X × Y) := by
  refine ⟨fun K hKc hKconn ↦ ?_⟩
  have hX := PunctiformSpace.out (Prod.fst '' K) (hKc.image continuous_fst)
    (hKconn.image Prod.fst continuous_fst.continuousOn)
  have hY := PunctiformSpace.out (Prod.snd '' K) (hKc.image continuous_snd)
    (hKconn.image Prod.snd continuous_snd.continuousOn)
  intro p hp q hq
  exact Prod.ext (hX ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩) (hY ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩)

/-- If `Y` is nonempty and `X` is not punctiform, then `X × Y` is not punctiform. -/
theorem prod_not_punctiform_of_left [Nonempty Y] (h : ¬PunctiformSpace X) :
    ¬PunctiformSpace (X × Y) := by
  intro _
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  apply h
  refine ⟨fun K hKc hKconn ↦ ?_⟩
  let ι : X → X × Y := fun x ↦ (x, y₀)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  have hss := PunctiformSpace.out (ι '' K) (hKc.image hι) (hKconn.image ι hι.continuousOn)
  intro x₁ hx₁ x₂ hx₂
  exact congrArg Prod.fst (hss ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩)

/-- If `X` is nonempty and `Y` is not punctiform, then `X × Y` is not punctiform. -/
theorem prod_not_punctiform_of_right [Nonempty X] (h : ¬PunctiformSpace Y) :
    ¬PunctiformSpace (X × Y) := by
  intro _
  have _ : PunctiformSpace (Y × X) :=
    (Homeomorph.punctiformSpace_iff (Homeomorph.prodComm X Y)).1 inferInstance
  exact prod_not_punctiform_of_left (X := Y) (Y := X) h inferInstance

/-- If `X` lacks the fixed-point property, then `X × Y` lacks the fixed-point property. -/
theorem prod_not_fixedPointProperty_of_left (h : ¬FixedPointProperty X) :
    ¬FixedPointProperty (X × Y) := by
  intro _
  apply h
  refine ⟨fun f hf ↦ ?_⟩
  obtain ⟨⟨x, y⟩, hfix⟩ := FixedPointProperty.out (Prod.map f id : X × Y → X × Y)
    (hf.prodMap continuous_id)
  exact ⟨x, congrArg Prod.fst hfix⟩

/-- If `Y` lacks the fixed-point property, then `X × Y` lacks the fixed-point property. -/
theorem prod_not_fixedPointProperty_of_right (h : ¬FixedPointProperty Y) :
    ¬FixedPointProperty (X × Y) := by
  intro _
  have _ : FixedPointProperty (Y × X) :=
    (Homeomorph.fixedPointProperty_iff (Homeomorph.prodComm X Y)).1 inferInstance
  exact prod_not_fixedPointProperty_of_left (X := Y) (Y := X) h inferInstance

/-- If `Y` is nonempty and `X` does not embed in `ℝ`, then `X × Y` does not embed in `ℝ`. -/
theorem prod_not_embeddableInRealLine_of_left [Nonempty Y] (h : ¬EmbeddableInRealLine X) :
    ¬EmbeddableInRealLine (X × Y) := by
  rintro ⟨f, hf⟩
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact h ⟨f ∘ fun x ↦ (x, y₀), hf.comp (isEmbedding_prodMkLeft y₀)⟩

/-- If `X` is nonempty and `Y` does not embed in `ℝ`, then `X × Y` does not embed in `ℝ`. -/
theorem prod_not_embeddableInRealLine_of_right [Nonempty X] (h : ¬EmbeddableInRealLine Y) :
    ¬EmbeddableInRealLine (X × Y) := by
  intro _
  have _ : EmbeddableInRealLine (Y × X) :=
    (Homeomorph.embeddableInRealLine_iff (Homeomorph.prodComm X Y)).1 inferInstance
  exact prod_not_embeddableInRealLine_of_left (X := Y) (Y := X) h inferInstance

/-- Private helper: deleting a single point from the product of two non-subsingleton preconnected
sets leaves a preconnected set. -/
private theorem isPreconnected_prod_diff_singleton {S : Set X} {T : Set Y}
    (hS : IsPreconnected S) (hT : IsPreconnected T)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {c d : Y} (hc : c ∈ T) (hd : d ∈ T) (hcd : c ≠ d)
    (p₀ : X × Y) : IsPreconnected ((S ×ˢ T) \ {p₀}) := by
  have hx₁ : ∃ x₁ ∈ S, x₁ ≠ p₀.1 := by
    by_cases h1 : a = p₀.1
    · exact ⟨b, hb, fun h2 ↦ hab (h1.trans h2.symm)⟩
    · exact ⟨a, ha, h1⟩
  have hy₁ : ∃ y₁ ∈ T, y₁ ≠ p₀.2 := by
    by_cases h1 : c = p₀.2
    · exact ⟨d, hd, fun h2 ↦ hcd (h1.trans h2.symm)⟩
    · exact ⟨c, hc, h1⟩
  obtain ⟨x₁, hx₁S, hx₁ne⟩ := hx₁
  obtain ⟨y₁, hy₁T, hy₁ne⟩ := hy₁
  let base : X × Y := (x₁, y₁)
  have hbase_mem : base ∈ (S ×ˢ T) \ {p₀} :=
    ⟨⟨hx₁S, hy₁T⟩, fun heq ↦ hx₁ne (congrArg Prod.fst heq)⟩
  have hcol : ∀ x ∈ S, x ≠ p₀.1 → IsPreconnected ({x} ×ˢ T) ∧ ({x} ×ˢ T) ⊆ (S ×ˢ T) \ {p₀} :=
    fun x hxS hxne ↦
      ⟨isPreconnected_singleton.prod hT, fun p ⟨hpx, hpT⟩ ↦
        ⟨⟨(mem_singleton_iff.1 hpx) ▸ hxS, hpT⟩,
         fun heq ↦ hxne ((mem_singleton_iff.1 hpx).symm.trans (congrArg Prod.fst heq))⟩⟩
  have hrow : ∀ y ∈ T, y ≠ p₀.2 → IsPreconnected (S ×ˢ {y}) ∧ (S ×ˢ {y}) ⊆ (S ×ˢ T) \ {p₀} :=
    fun y hyT hyne ↦
      ⟨hS.prod isPreconnected_singleton, fun p ⟨hpS, hpy⟩ ↦
        ⟨⟨hpS, (mem_singleton_iff.1 hpy) ▸ hyT⟩,
         fun heq ↦ hyne ((mem_singleton_iff.1 hpy).symm.trans (congrArg Prod.snd heq))⟩⟩
  have hchain : ∀ p ∈ (S ×ˢ T) \ {p₀},
      ∃ C : Set (X × Y), IsPreconnected C ∧ C ⊆ (S ×ˢ T) \ {p₀} ∧ p ∈ C ∧ base ∈ C := by
    rintro ⟨x, y⟩ ⟨⟨hxS, hyT⟩, hne⟩
    by_cases hx0 : x = p₀.1
    · have hy0 : y ≠ p₀.2 := fun hy0 ↦ hne (Prod.ext hx0 hy0)
      obtain ⟨hr_c, hr_sub⟩ := hrow y hyT hy0
      obtain ⟨hc_c, hc_sub⟩ := hcol x₁ hx₁S hx₁ne
      refine ⟨(S ×ˢ {y}) ∪ ({x₁} ×ˢ T), hr_c.union (x₁, y) ⟨hx₁S, rfl⟩ ⟨rfl, hyT⟩ hc_c,
        union_subset hr_sub hc_sub, Or.inl ⟨hxS, rfl⟩, Or.inr ⟨rfl, hy₁T⟩⟩
    · obtain ⟨hc_c, hc_sub⟩ := hcol x hxS hx0
      obtain ⟨hr_c, hr_sub⟩ := hrow y₁ hy₁T hy₁ne
      refine ⟨({x} ×ˢ T) ∪ (S ×ˢ {y₁}), hc_c.union (x, y₁) ⟨rfl, hy₁T⟩ ⟨hxS, rfl⟩ hr_c,
        union_subset hc_sub hr_sub, Or.inl ⟨rfl, hyT⟩, Or.inr ⟨hx₁S, rfl⟩⟩
  intro U V hUo hVo hcov ⟨p, hp, hpU⟩ ⟨q, hq, hqV⟩
  obtain ⟨Cp, hCpc, hCpsub, hpCp, hbaseCp⟩ := hchain p hp
  obtain ⟨Cq, hCqc, hCqsub, hqCq, hbaseCq⟩ := hchain q hq
  have hU_union : IsPreconnected (Cp ∪ Cq) := hCpc.union base hbaseCp hbaseCq hCqc
  obtain ⟨z, hz, hzUV⟩ := hU_union U V hUo hVo ((union_subset hCpsub hCqsub).trans hcov)
    ⟨p, Or.inl hpCp, hpU⟩ ⟨q, Or.inr hqCq, hqV⟩
  exact ⟨z, (union_subset hCpsub hCqsub) hz, hzUV⟩

/-- If neither `X` nor `Y` is totally path-disconnected, then `X × Y` does not embed in `ℝ`. -/
theorem prod_not_embeddableInRealLine_of_not_tpd (hX : ¬TotallyPathDisconnectedSpace X)
    (hY : ¬TotallyPathDisconnectedSpace Y) : ¬EmbeddableInRealLine (X × Y) := by
  rintro ⟨f, hf⟩
  have hX' : ∃ a b : X, a ≠ b ∧ Joined a b := by
    by_contra h
    push Not at h
    exact hX ⟨fun a b hab ↦ by_contra fun hne ↦ h a b hne hab⟩
  have hY' : ∃ c d : Y, c ≠ d ∧ Joined c d := by
    by_contra h
    push Not at h
    exact hY ⟨fun c d hcd ↦ by_contra fun hne ↦ h c d hne hcd⟩
  obtain ⟨a, b, hab, ⟨γ₁⟩⟩ := hX'
  obtain ⟨c, d, hcd, ⟨γ₂⟩⟩ := hY'
  let S : Set X := range γ₁
  let T : Set Y := range γ₂
  have hS : IsPreconnected S := isPreconnected_range γ₁.continuous
  have hT : IsPreconnected T := isPreconnected_range γ₂.continuous
  have ha : a ∈ S := ⟨0, γ₁.source⟩
  have hb : b ∈ S := ⟨1, γ₁.target⟩
  have hc : c ∈ T := ⟨0, γ₂.source⟩
  have hd : d ∈ T := ⟨1, γ₂.target⟩
  let q₁ : X × Y := (a, c)
  let q₂ : X × Y := (a, d)
  let q₃ : X × Y := (b, c)
  have hq₁ : q₁ ∈ S ×ˢ T := ⟨ha, hc⟩
  have hq₂ : q₂ ∈ S ×ˢ T := ⟨ha, hd⟩
  have hq₃ : q₃ ∈ S ×ˢ T := ⟨hb, hc⟩
  have h12 : f q₁ ≠ f q₂ := fun h ↦ hcd (congrArg Prod.snd (hf.injective h))
  have h13 : f q₁ ≠ f q₃ := fun h ↦ hab (congrArg Prod.fst (hf.injective h))
  have h23 : f q₂ ≠ f q₃ := fun h ↦ hab (congrArg Prod.fst (hf.injective h))
  have hmid : ∃ u ∈ S ×ˢ T, ∃ v ∈ S ×ˢ T, ∃ w ∈ S ×ˢ T, f u < f v ∧ f v < f w := by
    rcases lt_or_gt_of_ne h12 with h12lt | h21lt
    · rcases lt_or_gt_of_ne h23 with h23lt | h32lt
      · exact ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h12lt, h23lt⟩
      · rcases lt_or_gt_of_ne h13 with h13lt | h31lt
        · exact ⟨q₁, hq₁, q₃, hq₃, q₂, hq₂, h13lt, h32lt⟩
        · exact ⟨q₃, hq₃, q₁, hq₁, q₂, hq₂, h31lt, h12lt⟩
    · rcases lt_or_gt_of_ne h13 with h13lt | h31lt
      · exact ⟨q₂, hq₂, q₁, hq₁, q₃, hq₃, h21lt, h13lt⟩
      · rcases lt_or_gt_of_ne h23 with h23lt | h32lt
        · exact ⟨q₂, hq₂, q₃, hq₃, q₁, hq₁, h23lt, h31lt⟩
        · exact ⟨q₃, hq₃, q₂, hq₂, q₁, hq₁, h32lt, h21lt⟩
  obtain ⟨u, hu, v, hv, w, hw, huv, hvw⟩ := hmid
  have hconn : IsPreconnected ((S ×ˢ T) \ {v}) :=
    isPreconnected_prod_diff_singleton hS hT ha hb hab hc hd hcd v
  have himg_conn : IsPreconnected (f '' ((S ×ˢ T) \ {v})) :=
    hconn.image f hf.continuous.continuousOn
  have hu_mem : f u ∈ f '' ((S ×ˢ T) \ {v}) :=
    ⟨u, ⟨hu, fun heq ↦ huv.ne (congrArg f heq)⟩, rfl⟩
  have hw_mem : f w ∈ f '' ((S ×ˢ T) \ {v}) :=
    ⟨w, ⟨hw, fun heq ↦ hvw.ne' (congrArg f heq)⟩, rfl⟩
  have hv_mem : f v ∈ f '' ((S ×ˢ T) \ {v}) :=
    himg_conn.ordConnected.out hu_mem hw_mem ⟨huv.le, hvw.le⟩
  obtain ⟨z, ⟨_, hzv⟩, hfz⟩ := hv_mem
  exact hzv (hf.injective hfz)

/-- The product of two countable-dimensional spaces is countable-dimensional. -/
theorem prod_countableDimensional [CountableDimensionalSpace X] [CountableDimensionalSpace Y] :
    CountableDimensionalSpace (X × Y) := by
  obtain ⟨A, hAcov, hAzd⟩ := CountableDimensionalSpace.out (X := X)
  obtain ⟨B, hBcov, hBzd⟩ := CountableDimensionalSpace.out (X := Y)
  let C : ℕ → Set (X × Y) := fun k ↦ A (Nat.unpair k).1 ×ˢ B (Nat.unpair k).2
  refine ⟨C, ?_, fun k ↦ ?_⟩
  · ext ⟨x, y⟩
    simp only [mem_iUnion, mem_univ, iff_true, C]
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hAcov ▸ mem_univ x)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hBcov ▸ mem_univ y)
    refine ⟨Nat.pair m n, ?_⟩
    simpa [Nat.unpair_pair] using ⟨hm, hn⟩
  · have _ : ZeroDimensionalSpace (A (Nat.unpair k).1) := hAzd _
    have _ : ZeroDimensionalSpace (B (Nat.unpair k).2) := hBzd _
    exact (Homeomorph.zeroDimensionalSpace_iff
      (Homeomorph.Set.prod (A (Nat.unpair k).1) (B (Nat.unpair k).2))).2 inferInstance

/-- If `Y` is nonempty and `X` is not countable-dimensional, then `X × Y` is not
countable-dimensional. -/
theorem prod_not_countableDimensional_of_left [Nonempty Y] (h : ¬CountableDimensionalSpace X) :
    ¬CountableDimensionalSpace (X × Y) := by
  intro _
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact h (countableDimensional_of_isEmbedding (isEmbedding_prodMkLeft y₀))

/-- If `X` is nonempty and `Y` is not countable-dimensional, then `X × Y` is not
countable-dimensional. -/
theorem prod_not_countableDimensional_of_right [Nonempty X] (h : ¬CountableDimensionalSpace Y) :
    ¬CountableDimensionalSpace (X × Y) := by
  intro _
  have _ : CountableDimensionalSpace (Y × X) :=
    (Homeomorph.countableDimensionalSpace_iff (Homeomorph.prodComm X Y)).1 inferInstance
  exact prod_not_countableDimensional_of_left (X := Y) (Y := X) h inferInstance

/-- Private helper: covering dimension passes from `X × Y` to `X` when `Y` is nonempty. -/
private theorem coveringDimLe_of_prod_left [Nonempty Y] {n : ℕ} (h : CoveringDimLe (X × Y) n) :
    CoveringDimLe X n := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  intro m U hUo hUcov
  let U' : Fin m → Set (X × Y) := fun i ↦ U i ×ˢ univ
  have hU'cov : (⋃ i, U' i) = univ := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_univ, iff_true, U', mem_prod, and_true]
    exact mem_iUnion.1 (hUcov ▸ mem_univ x)
  obtain ⟨V', hV'o, hV'U', hV'cov, hV'ord⟩ :=
    h m U' (fun i ↦ (hUo i).prod isOpen_univ) hU'cov
  let ι : X → X × Y := fun x ↦ (x, y₀)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  refine ⟨fun i ↦ ι ⁻¹' V' i, fun i ↦ (hV'o i).preimage hι, fun i x hx ↦ (hV'U' i hx).1,
    by rw [← preimage_iUnion, hV'cov, preimage_univ], fun x ↦ hV'ord (x, y₀)⟩

/-- If `Y` is nonempty and `X` is not finite-dimensional, then `X × Y` is not
finite-dimensional. -/
theorem prod_not_finiteDimensional_of_left [Nonempty Y] (h : ¬FiniteDimensionalSpace X) :
    ¬FiniteDimensionalSpace (X × Y) := by
  rintro ⟨n, hn⟩
  exact h ⟨n, coveringDimLe_of_prod_left hn⟩

/-- If `X` is nonempty and `Y` is not finite-dimensional, then `X × Y` is not
finite-dimensional. -/
theorem prod_not_finiteDimensional_of_right [Nonempty X] (h : ¬FiniteDimensionalSpace Y) :
    ¬FiniteDimensionalSpace (X × Y) := by
  intro _
  have _ : FiniteDimensionalSpace (Y × X) :=
    (Homeomorph.finiteDimensionalSpace_iff (Homeomorph.prodComm X Y)).1 inferInstance
  exact prod_not_finiteDimensional_of_left (X := Y) (Y := X) h inferInstance

/-- If `Y` is nonempty and `X` does not have dimension at most one, then `X × Y` does not have
dimension at most one. -/
theorem prod_not_dimAtMostOne_of_left [Nonempty Y] (h : ¬DimAtMostOneSpace X) :
    ¬DimAtMostOneSpace (X × Y) := by
  rintro ⟨h1⟩
  exact h ⟨coveringDimLe_of_prod_left h1⟩

/-- If `X` is nonempty and `Y` does not have dimension at most one, then `X × Y` does not have
dimension at most one. -/
theorem prod_not_dimAtMostOne_of_right [Nonempty X] (h : ¬DimAtMostOneSpace Y) :
    ¬DimAtMostOneSpace (X × Y) := by
  intro _
  have _ : DimAtMostOneSpace (Y × X) :=
    (Homeomorph.dimAtMostOneSpace_iff (Homeomorph.prodComm X Y)).1 inferInstance
  exact prod_not_dimAtMostOne_of_left (X := Y) (Y := X) h inferInstance

/-- If `Y` is nonempty and `X` is not weakly infinite-dimensional, then `X × Y` is not weakly
infinite-dimensional. -/
theorem prod_not_weaklyInfiniteDimensional_of_left [Nonempty Y]
    (h : ¬WeaklyInfiniteDimensionalSpace X) : ¬WeaklyInfiniteDimensionalSpace (X × Y) := by
  intro _
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  apply h
  refine ⟨fun A B hAB ↦ ?_⟩
  have hAB' : ∀ n, IsClosed (A n ×ˢ (univ : Set Y)) ∧ IsClosed (B n ×ˢ (univ : Set Y)) ∧
      Disjoint (A n ×ˢ (univ : Set Y)) (B n ×ˢ (univ : Set Y)) := fun n ↦
    ⟨(hAB n).1.prod isClosed_univ, (hAB n).2.1.prod isClosed_univ,
     Set.disjoint_left.2 fun ⟨x, _⟩ hxA hxB ↦ Set.disjoint_left.1 (hAB n).2.2 hxA.1 hxB.1⟩
  obtain ⟨L, hLpart, hLempty⟩ := WeaklyInfiniteDimensionalSpace.out _ _ hAB'
  let ι : X → X × Y := fun x ↦ (x, y₀)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  refine ⟨fun n ↦ ι ⁻¹' L n, fun n ↦ ?_, by rw [← preimage_iInter, hLempty]; rfl⟩
  obtain ⟨hLc, U, V, hUo, hVo, hUV, hAU, hBV, hUVL⟩ := hLpart n
  refine ⟨hLc.preimage hι, ι ⁻¹' U, ι ⁻¹' V, hUo.preimage hι, hVo.preimage hι,
    hUV.preimage ι, fun x hx ↦ hAU ⟨hx, trivial⟩, fun x hx ↦ hBV ⟨hx, trivial⟩, ?_⟩
  rw [← preimage_union, hUVL, preimage_compl]

/-- If `X` is nonempty and `Y` is not weakly infinite-dimensional, then `X × Y` is not weakly
infinite-dimensional. -/
theorem prod_not_weaklyInfiniteDimensional_of_right [Nonempty X]
    (h : ¬WeaklyInfiniteDimensionalSpace Y) : ¬WeaklyInfiniteDimensionalSpace (X × Y) := by
  intro _
  have _ : WeaklyInfiniteDimensionalSpace (Y × X) :=
    (Homeomorph.weaklyInfiniteDimensionalSpace_iff (Homeomorph.prodComm X Y)).1 inferInstance
  exact prod_not_weaklyInfiniteDimensional_of_left (X := Y) (Y := X) h inferInstance

/-- Multiplying by a discrete space preserves `CoveringDimLe n`. -/
theorem prod_coveringDimLe_of_discrete [DiscreteTopology X] {n : ℕ} (hY : CoveringDimLe Y n) :
    CoveringDimLe (X × Y) n := by
  intro m U hUo hUcov
  have hslice : ∀ x : X, ∃ Vx : Fin m → Set Y,
      (∀ i, IsOpen (Vx i)) ∧ (∀ i, Vx i ⊆ (fun y ↦ (x, y)) ⁻¹' U i) ∧
      (⋃ i, Vx i) = univ ∧ ∀ y : Y, {i : Fin m | y ∈ Vx i}.ncard ≤ n + 1 := fun x ↦
    hY m (fun i ↦ (fun y ↦ (x, y)) ⁻¹' U i)
      (fun i ↦ (hUo i).preimage (continuous_const.prodMk continuous_id))
      (by rw [← preimage_iUnion, hUcov, preimage_univ])
  choose Vslice hVo hVU hVcov hVord using hslice
  let V : Fin m → Set (X × Y) := fun i ↦ ⋃ x : X, ({x} : Set X) ×ˢ Vslice x i
  refine ⟨V, fun i ↦ isOpen_iUnion fun x ↦ (isOpen_discrete {x}).prod (hVo x i), ?_, ?_, ?_⟩
  · rintro i ⟨x, y⟩ hy
    obtain ⟨x', hx'⟩ := mem_iUnion.1 hy
    have hxx' : x = x' := mem_singleton_iff.1 hx'.1
    subst hxx'
    exact hVU x i hx'.2
  · ext ⟨x, y⟩
    simp only [mem_iUnion, mem_univ, iff_true, V]
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hVcov x ▸ mem_univ y)
    exact ⟨i, x, rfl, hi⟩
  · intro ⟨x, y⟩
    have heq : {i : Fin m | (x, y) ∈ V i} = {i : Fin m | y ∈ Vslice x i} := by
      ext i
      simp only [mem_ofPred_eq, V, mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun ⟨x', hxx', hy⟩ ↦ hxx' ▸ hy, fun hy ↦ ⟨x, rfl, hy⟩⟩
    rw [heq]
    exact hVord x y

/-- Multiplying by a discrete space preserves dimension at most one. -/
theorem prod_dimAtMostOne_of_discrete [DiscreteTopology X] [DimAtMostOneSpace Y] :
    DimAtMostOneSpace (X × Y) :=
  ⟨prod_coveringDimLe_of_discrete DimAtMostOneSpace.out⟩

/-- Multiplying by a discrete space preserves finite dimensionality. -/
theorem prod_finiteDimensional_of_discrete [DiscreteTopology X] [FiniteDimensionalSpace Y] :
    FiniteDimensionalSpace (X × Y) :=
  let ⟨n, hn⟩ := FiniteDimensionalSpace.out (X := Y)
  ⟨n, prod_coveringDimLe_of_discrete hn⟩

/-- Multiplying a compact space by a compact zero-dimensional space preserves `CoveringDimLe n`. -/
theorem prod_coveringDimLe_of_compact_zeroDimensional_compact [CompactSpace X]
    [ZeroDimensionalSpace X] [CompactSpace Y] {n : ℕ} (hY : CoveringDimLe Y n) :
    CoveringDimLe (X × Y) n := by
  classical
  intro m U hUo hUcov
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hXYe : IsEmpty (X × Y) := ⟨fun p ↦ by
      have : p ∈ ⋃ i : Fin 0, U i := hUcov ▸ mem_univ p
      simp at this⟩
    exact coveringDimLe_of_isEmpty n 0 U hUo hUcov
  have hrect : ∀ p : X × Y, ∃ (C : Set X) (W : Set Y) (i : Fin m),
      IsClopen C ∧ p.1 ∈ C ∧ IsOpen W ∧ p.2 ∈ W ∧ C ×ˢ W ⊆ U i := by
    intro ⟨x, y⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hUcov ▸ mem_univ (x, y))
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hxU₁, hyU₂, hU₁₂⟩ :=
      isOpen_prod_iff.1 (hUo i) x y hi
    obtain ⟨C, hCcl, hxC, hCU₁⟩ :=
      (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.1 inferInstance)
        |>.exists_subset_of_mem_open hxU₁ hU₁o
    exact ⟨C, U₂, i, hCcl, hxC, hU₂o, hyU₂, (prod_mono hCU₁ Subset.rfl).trans hU₁₂⟩
  have htube : ∀ y : Y, ∃ (W : Set Y) (F : Finset (Set X)),
      IsOpen W ∧ y ∈ W ∧ (∀ C ∈ F, IsClopen C) ∧ (⋃ C ∈ F, C) = univ ∧
      ∀ C ∈ F, ∃ i : Fin m, C ×ˢ W ⊆ U i := by
    intro y
    choose Cx Wx ix hCx_cl hxCx hWx_o hyWx hCWx using fun x : X ↦ hrect (x, y)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover Cx (fun x ↦ (hCx_cl x).isOpen)
      (fun x _ ↦ mem_iUnion.2 ⟨x, hxCx x⟩)
    refine ⟨⋂ x ∈ t, Wx x, t.image Cx, isOpen_biInter_finset fun x _ ↦ hWx_o x,
      mem_iInter₂.2 fun x _ ↦ hyWx x, ?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hC
      exact hCx_cl x
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨x', hx't, hxCx'⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact ⟨Cx x', Finset.mem_image_of_mem Cx hx't, hxCx'⟩
    · intro C hC
      obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.1 hC
      exact ⟨ix x, (prod_mono Subset.rfl (biInter_subset_of_mem hxt)).trans (hCWx x)⟩
  choose Wy Fy hWyo hyWy hFycl hFycov hFyU using htube
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Wy hWyo
    (fun y _ ↦ mem_iUnion.2 ⟨y, hyWy y⟩)
  let A : Finset (Set X) := s.biUnion Fy
  have hAcl : ∀ C ∈ A, IsClopen C := by
    intro C hC
    obtain ⟨y, _, hCy⟩ := Finset.mem_biUnion.1 hC
    exact hFycl y C hCy
  let atom : Finset (Set X) → Set X := fun S ↦ (⋂ C ∈ S, C) ∩ (⋂ C ∈ A \ S, Cᶜ)
  have hatom_open : ∀ S ∈ A.powerset, IsOpen (atom S) := fun S hS ↦
    (isOpen_biInter_finset fun C hCS ↦ (hAcl C (Finset.mem_powerset.1 hS hCS)).isOpen).inter
      (isOpen_biInter_finset fun C hC ↦ (hAcl C (Finset.mem_sdiff.1 hC).1).isClosed.isOpen_compl)
  have hatom_disj : ∀ S₁ ∈ A.powerset, ∀ S₂ ∈ A.powerset, ∀ x : X,
      x ∈ atom S₁ → x ∈ atom S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ x hx₁ hx₂
    ext C
    constructor
    · intro hC
      by_contra hnot
      have hCA : C ∈ A := Finset.mem_powerset.1 hS₁ hC
      exact (mem_iInter₂.1 hx₂.2 C (Finset.mem_sdiff.2 ⟨hCA, hnot⟩)) (mem_iInter₂.1 hx₁.1 C hC)
    · intro hC
      by_contra hnot
      have hCA : C ∈ A := Finset.mem_powerset.1 hS₂ hC
      exact (mem_iInter₂.1 hx₁.2 C (Finset.mem_sdiff.2 ⟨hCA, hnot⟩)) (mem_iInter₂.1 hx₂.1 C hC)
  have hatom_mem : ∀ x : X, ∃ S ∈ A.powerset, x ∈ atom S := fun x ↦ by
    refine ⟨A.filter (fun C ↦ x ∈ C), Finset.mem_powerset.2 (Finset.filter_subset _ _),
      mem_iInter₂.2 fun C hC ↦ (Finset.mem_filter.1 hC).2,
      mem_iInter₂.2 fun C hC hxC ↦ (Finset.mem_sdiff.1 hC).2
        (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hC).1, hxC⟩)⟩
  let G : Finset (Set X) → Fin m → Set Y := fun S i ↦
    ⋃ (y ∈ s) (_ : atom S ×ˢ Wy y ⊆ U i), Wy y
  have hGo : ∀ S i, IsOpen (G S i) := fun S i ↦
    isOpen_biUnion fun y _ ↦ isOpen_iUnion fun _ ↦ hWyo y
  have hGcov : ∀ S ∈ A.powerset, (⋃ i, G S i) = univ := fun S _ ↦ by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true, G]
    obtain ⟨y₀, hy₀s, hyWy₀⟩ := mem_iUnion₂.1 (hs (mem_univ y))
    rcases (atom S).eq_empty_or_nonempty with hempty | ⟨x, hx⟩
    · refine ⟨⟨0, hm⟩, y₀, hy₀s, ?_, hyWy₀⟩
      rw [hempty, empty_prod]
      exact empty_subset _
    · obtain ⟨C, hCF, hxC⟩ := mem_iUnion₂.1 (hFycov y₀ ▸ mem_univ x)
      obtain ⟨i, hi⟩ := hFyU y₀ C hCF
      have hCS : C ∈ S := by
        by_contra hnot
        have hCA : C ∈ A := Finset.mem_biUnion.2 ⟨y₀, hy₀s, hCF⟩
        exact (mem_iInter₂.1 hx.2 C (Finset.mem_sdiff.2 ⟨hCA, hnot⟩)) hxC
      have hatom_sub : atom S ⊆ C := fun a ha ↦ mem_iInter₂.1 ha.1 C hCS
      exact ⟨i, y₀, hy₀s, (prod_mono hatom_sub Subset.rfl).trans hi, hyWy₀⟩
  have hshrink : ∀ S : A.powerset, ∃ H : Fin m → Set Y,
      (∀ i, IsOpen (H i)) ∧ (∀ i, H i ⊆ G S.val i) ∧ (⋃ i, H i) = univ ∧
      ∀ y : Y, {i : Fin m | y ∈ H i}.ncard ≤ n + 1 :=
    fun S ↦ hY m (G S.val) (hGo S.val) (hGcov S.val S.property)
  choose H hHo hHG hHcov hHord using hshrink
  let V : Fin m → Set (X × Y) := fun i ↦ ⋃ S : A.powerset, atom S.val ×ˢ H S i
  refine ⟨V, fun i ↦ isOpen_iUnion fun S ↦ (hatom_open S.val S.property).prod (hHo S i),
    ?_, ?_, ?_⟩
  · rintro i ⟨x, y⟩ hxy
    obtain ⟨S, hxS, hyH⟩ := mem_iUnion.1 hxy
    have hyG : y ∈ G S.val i := hHG S i hyH
    simp only [G, mem_iUnion] at hyG
    obtain ⟨y₀, _, hsub, hyWy₀⟩ := hyG
    exact hsub ⟨hxS, hyWy₀⟩
  · ext ⟨x, y⟩
    simp only [mem_iUnion, mem_univ, iff_true, V]
    obtain ⟨S, hSp, hxS⟩ := hatom_mem x
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hHcov ⟨S, hSp⟩ ▸ mem_univ y)
    exact ⟨i, ⟨S, hSp⟩, hxS, hi⟩
  · intro ⟨x, y⟩
    obtain ⟨S₀, hS₀p, hxS₀⟩ := hatom_mem x
    have heq : {i : Fin m | (x, y) ∈ V i} = {i : Fin m | y ∈ H ⟨S₀, hS₀p⟩ i} := by
      ext i
      simp only [mem_ofPred_eq, V, mem_iUnion, mem_prod]
      constructor
      · rintro ⟨S, hxS, hyH⟩
        have hSeq : S = ⟨S₀, hS₀p⟩ := Subtype.ext (hatom_disj S.val S.property S₀ hS₀p x hxS hxS₀)
        exact hSeq ▸ hyH
      · intro hyH
        exact ⟨⟨S₀, hS₀p⟩, hxS₀, hyH⟩
    rw [heq]
    exact hHord ⟨S₀, hS₀p⟩ y

/-- Multiplying a compact space of dimension at most one by a compact zero-dimensional space
preserves dimension at most one. -/
theorem prod_dimAtMostOne_of_compact_zeroDimensional_compact [CompactSpace X]
    [ZeroDimensionalSpace X] [CompactSpace Y] [DimAtMostOneSpace Y] :
    DimAtMostOneSpace (X × Y) :=
  ⟨prod_coveringDimLe_of_compact_zeroDimensional_compact DimAtMostOneSpace.out⟩

/-- Multiplying a compact finite-dimensional space by a compact zero-dimensional space preserves
finite dimensionality. -/
theorem prod_finiteDimensional_of_compact_zeroDimensional_compact [CompactSpace X]
    [ZeroDimensionalSpace X] [CompactSpace Y] [FiniteDimensionalSpace Y] :
    FiniteDimensionalSpace (X × Y) :=
  let ⟨n, hn⟩ := FiniteDimensionalSpace.out (X := Y)
  ⟨n, prod_coveringDimLe_of_compact_zeroDimensional_compact hn⟩

/-! ### Section C: Countable power `ℕ → X` -/

/-- A countable power of a contractible space is contractible. -/
theorem piNat_contractible [ContractibleSpace X] : ContractibleSpace (ℕ → X) := by
  rw [contractible_iff_id_nullhomotopic] at *
  obtain ⟨x₀, ⟨H⟩⟩ := ‹∃ x₀ : X, _›
  exact ⟨fun _ ↦ x₀, ⟨{
    toFun := fun p n ↦ H (p.1, p.2 n)
    continuous_toFun := continuous_pi fun n ↦
      H.continuous.comp (continuous_fst.prodMk ((continuous_apply n).comp continuous_snd))
    map_zero_left := fun f ↦ funext fun n ↦ H.map_zero_left (f n)
    map_one_left := fun f ↦ funext fun n ↦ H.map_one_left (f n) }⟩⟩

/-- A countable power of a homogeneous space is homogeneous. -/
theorem piNat_homogeneous [HomogeneousSpace X] : HomogeneousSpace (ℕ → X) := by
  refine ⟨fun f g ↦ ?_⟩
  choose h hh using fun n : ℕ ↦ HomogeneousSpace.out (f n) (g n)
  exact ⟨Homeomorph.piCongrRight h, funext hh⟩

/-- A countable power of a bihomogeneous space is bihomogeneous. -/
theorem piNat_bihomogeneous [BihomogeneousSpace X] : BihomogeneousSpace (ℕ → X) := by
  refine ⟨fun f g ↦ ?_⟩
  choose h h1 h2 using fun n : ℕ ↦ BihomogeneousSpace.out (f n) (g n)
  exact ⟨Homeomorph.piCongrRight h, funext h1, funext h2⟩

/-- A countable power of a space admitting a topological group structure admits one. -/
theorem piNat_admitsTopologicalGroupStructure [AdmitsTopologicalGroupStructure X] :
    AdmitsTopologicalGroupStructure (ℕ → X) := by
  obtain ⟨g, hg⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  let _ : Group X := g
  have _ : IsTopologicalGroup X := hg
  exact ⟨inferInstance, inferInstance⟩

/-- A countable power of a non-compact space is nowhere locally compact. -/
theorem piNat_nowhereLocallyCompact (h : ¬CompactSpace X) :
    NowhereLocallyCompactSpace (ℕ → X) := by
  classical
  rw [nowhereLocallyCompactSpace_iff_no_compact_nhds]
  rintro f ⟨K, hKn, hKc⟩
  rw [nhds_pi, Filter.mem_pi] at hKn
  obtain ⟨I, hIfin, t, ht, hIt⟩ := hKn
  obtain ⟨i, _, hi⟩ := (infinite_univ.sdiff hIfin).nonempty
  have hsurj : Function.eval i '' K = univ := eq_univ_of_forall fun x ↦
    ⟨Function.update f i x, hIt fun j hj ↦ by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      exact mem_of_mem_nhds (ht j), by simp⟩
  exact h (isCompact_univ_iff.1 (hsurj ▸ hKc.image (continuous_apply i)))

/-- A countable power of a nontrivial space has no isolated points. -/
theorem piNat_not_hasIsolatedPoint [Nontrivial X] : ¬HasIsolatedPoint (ℕ → X) := by
  classical
  rintro ⟨f, hf⟩
  have hfn : ({f} : Set (ℕ → X)) ∈ 𝓝 f := hf.mem_nhds rfl
  rw [nhds_pi, Filter.mem_pi] at hfn
  obtain ⟨I, hIfin, t, ht, hIt⟩ := hfn
  obtain ⟨i, _, hi⟩ := (infinite_univ.sdiff hIfin).nonempty
  obtain ⟨x, hx⟩ := exists_ne (f i)
  have hmem : Function.update f i x ∈ ({f} : Set (ℕ → X)) := hIt fun j hj ↦ by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    exact mem_of_mem_nhds (ht j)
  have heq : Function.update f i x i = f i := congrFun (mem_singleton_iff.1 hmem) i
  exact hx (by simpa using heq)

/-- A countable power of a punctiform space is punctiform. -/
theorem piNat_punctiform [PunctiformSpace X] : PunctiformSpace (ℕ → X) := by
  refine ⟨fun K hKc hKconn f hf g hg ↦ funext fun n ↦ ?_⟩
  have hss := PunctiformSpace.out (Function.eval n '' K)
    (hKc.image (continuous_apply n))
    (hKconn.image (Function.eval n) (continuous_apply n).continuousOn)
  exact hss ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩

/-- A countable power of a nontrivial space is not rigid. -/
theorem piNat_not_rigid [Nontrivial X] : ¬RigidSpace (ℕ → X) := by
  intro _
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  let swap01 : (ℕ → X) ≃ₜ (ℕ → X) :=
    Homeomorph.piCongrLeft (Y := fun _ : ℕ ↦ X) (Equiv.swap (0 : ℕ) 1)
  have heq : swap01 = Homeomorph.refl (ℕ → X) := RigidSpace.out swap01
  let f : ℕ → X := fun n ↦ if n = 0 then a else b
  have h0 : swap01 f 0 = f 0 := congrFun (congrArg (fun g : (ℕ → X) ≃ₜ (ℕ → X) ↦ g f) heq) 0
  have hswap : swap01 f 0 = b := by
    change f ((Equiv.swap (0 : ℕ) 1).symm 0) = b
    simp [f]
  have hf0 : f 0 = a := by simp [f]
  exact hab (hf0.symm.trans (h0.symm.trans hswap))

/-- If `X` lacks the fixed-point property, then `ℕ → X` lacks the fixed-point property. -/
theorem piNat_not_fixedPointProperty (h : ¬FixedPointProperty X) :
    ¬FixedPointProperty (ℕ → X) := by
  intro _
  apply h
  refine ⟨fun f hf ↦ ?_⟩
  obtain ⟨g, hg⟩ := FixedPointProperty.out (fun g : ℕ → X ↦ fun n ↦ f (g n))
    (continuous_pi fun n ↦ hf.comp (continuous_apply n))
  exact ⟨g 0, congrFun hg 0⟩

/-! ### Section D: One-point compactification `OnePoint X` -/

/-- No one-point compactification is nowhere locally compact. -/
theorem onePoint_not_nowhereLocallyCompact : ¬NowhereLocallyCompactSpace (OnePoint X) := by
  intro _
  have hint : interior (univ : Set (OnePoint X)) = ∅ :=
    NowhereLocallyCompactSpace.out univ isCompact_univ
  rw [interior_univ] at hint
  exact (univ_nonempty (α := OnePoint X)).ne_empty hint

/-- The one-point compactification of a space with a countable dispersion set has a countable
dispersion set. -/
theorem onePoint_hasCountableDispersionSet [HasCountableDispersionSet X] :
    HasCountableDispersionSet (OnePoint X) := by
  obtain ⟨D, hDc, hDt⟩ := HasCountableDispersionSet.exists_set (X := X)
  refine ⟨insert (OnePoint.infty : OnePoint X) ((↑) '' D), (hDc.image _).insert _, ?_⟩
  have hcompl : (insert (OnePoint.infty : OnePoint X) ((↑) '' D))ᶜ = (↑) '' Dᶜ := by
    ext z
    cases z with
    | infty => simp
    | coe x => simp
  rw [hcompl]
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.isTotallyDisconnected_image.mpr hDt

/-- The one-point compactification of a countable-dimensional space is countable-dimensional. -/
theorem onePoint_countableDimensional [CountableDimensionalSpace X] :
    CountableDimensionalSpace (OnePoint X) := by
  obtain ⟨A, hAcov, hAzd⟩ := CountableDimensionalSpace.out (X := X)
  let B : ℕ → Set (OnePoint X) := fun n ↦ match n with
    | 0 => {OnePoint.infty}
    | k + 1 => (↑) '' A k
  refine ⟨B, ?_, fun n ↦ ?_⟩
  · ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    cases z with
    | infty => exact ⟨0, rfl⟩
    | coe x =>
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hAcov ▸ mem_univ x)
      exact ⟨k + 1, x, hk, rfl⟩
  · cases n with
    | zero =>
      have _ : Subsingleton (B 0) :=
        ⟨fun a b ↦ Subtype.ext ((mem_singleton_iff.1 a.property).trans
          (mem_singleton_iff.1 b.property).symm)⟩
      infer_instance
    | succ k =>
      have _ : ZeroDimensionalSpace (A k) := hAzd k
      have hpre : ∀ z : B (k + 1), ∃ x ∈ A k, (x : OnePoint X) = z.val := fun z ↦ z.property
      let e : A k ≃ₜ B (k + 1) :=
        { toFun := fun x ↦ ⟨(x.val : OnePoint X), x.val, x.property, rfl⟩
          invFun := fun z ↦ ⟨(hpre z).choose, (hpre z).choose_spec.1⟩
          left_inv := fun x ↦ Subtype.ext (OnePoint.coe_injective (hpre _).choose_spec.2)
          right_inv := fun z ↦ Subtype.ext (hpre z).choose_spec.2
          continuous_toFun :=
            (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := by
            rw [continuous_induced_rng]
            have hcomp : ((↑) : X → OnePoint X) ∘ (fun z : B (k + 1) ↦ (hpre z).choose) =
                Subtype.val := by
              funext z; exact (hpre z).choose_spec.2
            exact OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2
              (hcomp.symm ▸ continuous_subtype_val) }
      exact (Homeomorph.zeroDimensionalSpace_iff e).1 inferInstance

/-- The one-point compactification of a countable discrete space embeds into `ℝ`. -/
theorem onePoint_embeddableInRealLine_of_discrete_countable [DiscreteTopology X] [Countable X] :
    EmbeddableInRealLine (OnePoint X) := by
  obtain ⟨e, he⟩ := exists_injective_nat X
  let f : OnePoint X → ℝ := fun z ↦ match z with
    | OnePoint.infty => 0
    | (x : X) => 1 / ((e x : ℝ) + 1)
  have hf_inj : Injective f := by
    intro z₁ z₂ hz
    cases z₁ with
    | infty =>
      cases z₂ with
      | infty => rfl
      | coe x₂ =>
        have hpos : (0 : ℝ) < 1 / ((e x₂ : ℝ) + 1) := by positivity
        dsimp [f] at hz
        linarith
    | coe x₁ =>
      cases z₂ with
      | infty =>
        have hpos : (0 : ℝ) < 1 / ((e x₁ : ℝ) + 1) := by positivity
        dsimp [f] at hz
        linarith
      | coe x₂ =>
        dsimp [f] at hz
        have h1 : (0 : ℝ) < (e x₁ : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (e x₂ : ℝ) + 1 := by positivity
        have heq : (e x₁ : ℝ) + 1 = (e x₂ : ℝ) + 1 := by
          have := (div_eq_div_iff h1.ne' h2.ne').1 hz
          linarith
        have hnat : e x₁ = e x₂ := by exact_mod_cast (show (e x₁ : ℝ) = (e x₂ : ℝ) by linarith)
        exact congrArg ((↑) : X → OnePoint X) (he hnat)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    cases z with
    | coe x =>
      have hopen : IsOpen ({(x : OnePoint X)} : Set (OnePoint X)) := by
        simpa [image_singleton] using OnePoint.isOpenEmbedding_coe.isOpenMap {x} (isOpen_discrete _)
      rw [ContinuousAt, tendsto_nhds]
      intro U _ hxU
      exact Filter.mem_of_superset (hopen.mem_nhds rfl) fun w hw ↦
        (mem_singleton_iff.1 hw).symm ▸ hxU
    | infty =>
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      let K : Set X := {x : X | e x ≤ N}
      have hKfin : K.Finite := (finite_le_nat N).preimage he.injOn
      have hUopen : IsOpen (((↑) '' K)ᶜ : Set (OnePoint X)) := by
        rw [OnePoint.isOpen_iff_of_mem (by simp)]
        refine ⟨isClosed_discrete _, ?_⟩
        have heq : (((↑) : X → OnePoint X) ⁻¹' ((↑) '' K)ᶜ)ᶜ = K := by
          ext x; simp [OnePoint.coe_injective.eq_iff]
        rw [heq]
        exact hKfin.isCompact
      refine Filter.mem_of_superset (hUopen.mem_nhds (by simp)) fun w hw ↦ ?_
      cases w with
      | infty => simpa [f] using hε
      | coe x =>
        have hxK : x ∉ K := fun hxK ↦ hw ⟨x, hxK, rfl⟩
        have hgt : N < e x := not_le.1 hxK
        have hle : (N : ℝ) + 1 ≤ (e x : ℝ) + 1 := by
          have : N + 1 ≤ e x := hgt
          exact_mod_cast Nat.le_succ_of_le this
        have hpos : (0 : ℝ) < (e x : ℝ) + 1 := by positivity
        have hdiv : 1 / ((e x : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hle
        change dist (f x) (f OnePoint.infty) < ε
        rw [Real.dist_eq]
        dsimp [f]
        rw [sub_zero, abs_of_pos (one_div_pos.2 hpos)]
        exact lt_of_le_of_lt hdiv hN
  exact ⟨f, (hf_cont.isClosedEmbedding hf_inj).isEmbedding⟩

/-! ### Section E: Uniform cone `UniformCone X` -/

/-- Private helper: scaling a cone height by `(1 - t)` with `t ∈ [0, 1)` stays in `(0, 1]`. -/
private def scaleConeHeight (t : unitInterval) (ht : t.val < 1) (h : ConeHeight) : ConeHeight :=
  ⟨(1 - t.val) * h.val,
    mul_pos (sub_pos.2 ht) h.property.1,
    by nlinarith [t.property.1, t.property.2, h.property.1, h.property.2]⟩

/-- Every uniform cone is contractible (by radial contraction to the apex). -/
theorem uniformCone_contractible : ContractibleSpace (TopologyByExample.UniformCone X) := by
  rw [contractible_iff_id_nullhomotopic]
  let Hfun : unitInterval × TopologyByExample.UniformCone X → TopologyByExample.UniformCone X :=
    fun p ↦ match p.2 with
      | none => UniformCone.apex
      | some q =>
        if ht : p.1.val < 1 then
          UniformCone.of (q.1, scaleConeHeight p.1 ht q.2)
        else
          UniformCone.apex
  have hheight : ∀ p : unitInterval × TopologyByExample.UniformCone X,
      UniformCone.height (Hfun p) = (1 - p.1.val) * UniformCone.height p.2 := by
    rintro ⟨t, z⟩
    cases z with
    | none =>
      change UniformCone.height (UniformCone.apex : UniformCone X) =
        (1 - t.val) * UniformCone.height (UniformCone.apex : UniformCone X)
      simp [UniformCone.height_apex]
    | some q =>
      change UniformCone.height
          (if ht : t.val < 1 then UniformCone.of (q.1, scaleConeHeight t ht q.2)
           else UniformCone.apex) =
        (1 - t.val) * UniformCone.height (UniformCone.of q)
      by_cases ht : t.val < 1
      · simp [ht, scaleConeHeight, UniformCone.height_of]
      · have ht1 : t.val = 1 := le_antisymm t.property.2 (not_lt.1 ht)
        simp [ht1, UniformCone.height_apex]
  have hcont : Continuous Hfun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, z⟩
    rw [ContinuousAt, tendsto_nhds]
    intro U hUo hUmem
    cases hval : Hfun (t, z) with
    | none =>
      have hval' : Hfun (t, z) = UniformCone.apex := hval
      have hapex : UniformCone.apex ∈ U := hval' ▸ hUmem
      obtain ⟨ε, hε, hstrip⟩ := UniformCone.exists_strip_subset (hUo.mem_nhds hapex)
      have hch : Continuous (fun p : unitInterval × TopologyByExample.UniformCone X ↦
          (1 - p.1.val) * UniformCone.height p.2) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (UniformCone.continuous_height.comp continuous_snd)
      have h0 : (1 - t.val) * UniformCone.height z < ε := by
        rw [← hheight (t, z), hval', UniformCone.height_apex]
        exact hε
      exact Filter.mem_of_superset ((isOpen_lt hch continuous_const).mem_nhds h0)
        fun p hp ↦ hstrip (show UniformCone.height (Hfun p) < ε by rw [hheight p]; exact hp)
    | some r =>
      have hval' : Hfun (t, z) = UniformCone.of r := hval
      cases z with
      | none =>
        exact absurd hval' (UniformCone.of_ne_apex r).symm
      | some q =>
        have ht : t.val < 1 := by
          by_contra hnot
          have heq : Hfun (t, UniformCone.of q) = UniformCone.apex := by
            change (if ht : t.val < 1 then _ else UniformCone.apex) = UniformCone.apex
            simp [hnot]
          exact UniformCone.of_ne_apex r (hval'.symm.trans heq)
        have hreq : r = (q.1, scaleConeHeight t ht q.2) := by
          have heq : Hfun (t, UniformCone.of q) =
              UniformCone.of (q.1, scaleConeHeight t ht q.2) := by
            change (if h : t.val < 1 then _ else UniformCone.apex) = _
            simp [ht]
          exact UniformCone.of_injective (hval'.symm.trans heq)
        have hrU : r ∈ UniformCone.of ⁻¹' U := show UniformCone.of r ∈ U from hval' ▸ hUmem
        have hUpre_o : IsOpen (UniformCone.of ⁻¹' U) := ((UniformCone.isOpen_iff U).1 hUo).1
        obtain ⟨W₁, W₂, hW₁o, hW₂o, hq₁W₁, hr₂W₂, hW₁₂⟩ :=
          isOpen_prod_iff.1 hUpre_o r.1 r.2 hrU
        obtain ⟨W₂', hW₂'o, hW₂'eq⟩ := isOpen_induced_iff.1 hW₂o
        have hscale_cont : Continuous (fun p : unitInterval × ConeHeight ↦
            (1 - p.1.val) * p.2.val) :=
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_subtype_val.comp continuous_snd)
        have hpreW₂' : (t, q.2) ∈ (fun p : unitInterval × ConeHeight ↦
            (1 - p.1.val) * p.2.val) ⁻¹' W₂' := by
          have hr₂mem : r.2 ∈ Subtype.val ⁻¹' W₂' := hW₂'eq.symm ▸ hr₂W₂
          simpa [hreq, scaleConeHeight] using hr₂mem
        obtain ⟨N₁, N₂, hN₁o, hN₂o, htN₁, hq₂N₂, hN₁₂⟩ :=
          isOpen_prod_iff.1 (hW₂'o.preimage hscale_cont) t q.2 hpreW₂'
        let M₁ : Set unitInterval := N₁ ∩ {s : unitInterval | s.val < 1}
        have hM₁o : IsOpen M₁ :=
          hN₁o.inter (isOpen_lt continuous_subtype_val continuous_const)
        have hM₂o : IsOpen (UniformCone.of '' (W₁ ×ˢ N₂)) :=
          UniformCone.isOpen_image_of (hW₁o.prod hN₂o)
        have hq₁W₁' : q.1 ∈ W₁ := by simpa [hreq] using hq₁W₁
        refine Filter.mem_of_superset
          ((hM₁o.prod hM₂o).mem_nhds ⟨⟨htN₁, ht⟩, ⟨q, ⟨hq₁W₁', hq₂N₂⟩, rfl⟩⟩) ?_
        rintro ⟨s, w⟩ ⟨⟨hsN₁, hs1⟩, ⟨q', ⟨hq'₁, hq'₂⟩, rfl⟩⟩
        have hs1' : s.val < 1 := hs1
        change Hfun (s, UniformCone.of q') ∈ U
        have hval_s : Hfun (s, UniformCone.of q') =
            UniformCone.of (q'.1, scaleConeHeight s hs1' q'.2) := by
          change (if h : s.val < 1 then _ else UniformCone.apex) = _
          simp only [hs1', ↓reduceDIte]
        rw [hval_s]
        have hmemW₂ : scaleConeHeight s hs1' q'.2 ∈ W₂ := by
          rw [← hW₂'eq]
          exact hN₁₂ (show (s, q'.2) ∈ N₁ ×ˢ N₂ from ⟨hsN₁, hq'₂⟩)
        exact hW₁₂ ⟨hq'₁, hmemW₂⟩
  have hzero : ∀ z : TopologyByExample.UniformCone X, Hfun (0, z) = z := by
    intro z
    cases z with
    | none => rfl
    | some p =>
      rcases p with ⟨x, h⟩
      have h0 : (0 : unitInterval).val < 1 := by norm_num
      change (if ht : (0 : unitInterval).val < 1 then
        UniformCone.of (x, scaleConeHeight 0 ht h) else UniformCone.apex) =
        UniformCone.of (x, h)
      simp only [h0, ↓reduceDIte]
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      change (1 - (0 : ℝ)) * h.val = h.val
      ring
  have hone : ∀ z : TopologyByExample.UniformCone X, Hfun (1, z) = UniformCone.apex := by
    intro z
    cases z with
    | none => rfl
    | some q =>
      change (if ht : (1 : unitInterval).val < 1 then _ else UniformCone.apex) = UniformCone.apex
      simp
  exact ⟨UniformCone.apex, ⟨{
    toFun := Hfun
    continuous_toFun := hcont
    map_zero_left := hzero
    map_one_left := hone }⟩⟩

/-- If `X` is not rigid, then `UniformCone X` is not rigid. -/
theorem uniformCone_not_rigid (h : ¬RigidSpace X) :
    ¬RigidSpace (TopologyByExample.UniformCone X) := by
  intro _
  apply h
  refine ⟨fun f ↦ ?_⟩
  let lift : (X ≃ₜ X) → TopologyByExample.UniformCone X → TopologyByExample.UniformCone X :=
    fun g z ↦ match z with
      | none => UniformCone.apex
      | some p => UniformCone.of (g p.1, p.2)
  have hlift_cont : ∀ g : X ≃ₜ X, Continuous (lift g) := fun g ↦ by
    rw [continuous_def]
    intro U hUo
    rw [UniformCone.isOpen_iff] at hUo ⊢
    refine ⟨?_, ?_⟩
    · have heq : UniformCone.of ⁻¹' (lift g ⁻¹' U) =
          (Prod.map g id) ⁻¹' (UniformCone.of ⁻¹' U) := by
        ext ⟨x, t⟩; rfl
      rw [heq]
      exact hUo.1.preimage (g.continuous.prodMap continuous_id)
    · intro ha
      obtain ⟨ε, hε, hstrip⟩ := hUo.2 ha
      exact ⟨ε, hε, fun p hp ↦ hstrip (g p.1, p.2) hp⟩
  let F : TopologyByExample.UniformCone X ≃ₜ TopologyByExample.UniformCone X :=
    { toFun := lift f
      invFun := lift f.symm
      left_inv := fun z ↦ by
        cases z with
        | none => rfl
        | some p =>
          change UniformCone.of (f.symm (f p.1), p.2) = UniformCone.of p
          simp
      right_inv := fun z ↦ by
        cases z with
        | none => rfl
        | some p =>
          change UniformCone.of (f (f.symm p.1), p.2) = UniformCone.of p
          simp
      continuous_toFun := hlift_cont f
      continuous_invFun := hlift_cont f.symm }
  have hFid : F = Homeomorph.refl _ := RigidSpace.out F
  ext x
  have hx := congrArg (fun g : TopologyByExample.UniformCone X ≃ₜ TopologyByExample.UniformCone X ↦
    g (UniformCone.base x)) hFid
  exact congrArg Prod.fst (UniformCone.of_injective hx)

end TopologyByExample.PolishSpaces
