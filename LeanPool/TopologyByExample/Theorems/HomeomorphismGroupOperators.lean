/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import LeanPool.TopologyByExample.Operators.ClosedExtension
public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupCore

/-!
# Operator transfer theorems for homeomorphism group properties

This file proves transfer and obstruction theorems for homeomorphism-group properties across
disjoint sums (`X ⊕ Y`), finite products (`X × Y`), and countable powers (`ℕ → X`), including
the general invariant-summand product decomposition `Homeo(X ⊕ Y) ≃ₜ Homeo(X) × Homeo(Y)` when
every autohomeomorphism preserves each summand.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.HomeoGroups

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Sum embeddings `Homeo(X) ↪ Homeo(X ⊕ Y)` -/

/-- Extend `h : X ≃ₜ X` by the identity on `Y` to an autohomeomorphism of `X ⊕ Y`. -/
def sumMapLeft (h : X ≃ₜ X) : (X ⊕ Y) ≃ₜ (X ⊕ Y) :=
  h.sumCongr (Homeomorph.refl Y)

/-- Extend `k : Y ≃ₜ Y` by the identity on `X` to an autohomeomorphism of `X ⊕ Y`. -/
def sumMapRight (k : Y ≃ₜ Y) : (X ⊕ Y) ≃ₜ (X ⊕ Y) :=
  (Homeomorph.refl X).sumCongr k

@[simp] theorem sumMapLeft_inl (h : X ≃ₜ X) (x : X) :
    sumMapLeft (Y := Y) h (Sum.inl x) = Sum.inl (h x) := rfl

@[simp] theorem sumMapLeft_inr (h : X ≃ₜ X) (y : Y) :
    sumMapLeft (Y := Y) h (Sum.inr y) = Sum.inr y := rfl

@[simp] theorem sumMapRight_inl (k : Y ≃ₜ Y) (x : X) :
    sumMapRight (X := X) k (Sum.inl x) = Sum.inl x := rfl

@[simp] theorem sumMapRight_inr (k : Y ≃ₜ Y) (y : Y) :
    sumMapRight (X := X) k (Sum.inr y) = Sum.inr (k y) := rfl

theorem sumMapLeft_injective : Injective (sumMapLeft (X := X) (Y := Y)) := by
  intro f g h
  ext x
  have := congrArg (fun k : (X ⊕ Y) ≃ₜ (X ⊕ Y) ↦ k (Sum.inl x)) h
  exact Sum.inl_injective this

theorem sumMapRight_injective : Injective (sumMapRight (X := X) (Y := Y)) := by
  intro f g h
  ext y
  have := congrArg (fun k : (X ⊕ Y) ≃ₜ (X ⊕ Y) ↦ k (Sum.inr y)) h
  exact Sum.inr_injective this

/-- `StronglyLocallyHomogeneousSpace` holds on `X ⊕ Y` iff it holds on both `X` and `Y`. -/
theorem sum_slh_iff :
    StronglyLocallyHomogeneousSpace (X ⊕ Y) ↔
      StronglyLocallyHomogeneousSpace X ∧ StronglyLocallyHomogeneousSpace Y := by
  have hinl : IsOpenEmbedding (Sum.inl : X → X ⊕ Y) := IsOpenEmbedding.inl
  have hinr : IsOpenEmbedding (Sum.inr : Y → X ⊕ Y) := IsOpenEmbedding.inr
  constructor
  · intro _
    constructor
    · refine ⟨fun x W hWo hxW ↦ ?_⟩
      obtain ⟨U, hUo, hxU, hUW, hU⟩ := StronglyLocallyHomogeneousSpace.out (Sum.inl x : X ⊕ Y)
        (Sum.inl '' W) (hinl.isOpenMap W hWo) ⟨x, hxW, rfl⟩
      refine ⟨Sum.inl ⁻¹' U, hUo.preimage continuous_inl, hxU, ?_, ?_⟩
      · intro z hz
        obtain ⟨w, hwW, hweq⟩ := hUW hz
        exact Sum.inl_injective hweq ▸ hwW
      · intro a ha b hb
        obtain ⟨h, hab, hfix⟩ := hU (Sum.inl a) ha (Sum.inl b) hb
        have hmem_inl : ∀ z : X, ∃ w : X, h (Sum.inl z) = Sum.inl w := fun z ↦ by
          by_cases hz : Sum.inl z ∈ U
          · obtain ⟨w, _, hw⟩ := hUW (by
              by_contra hnot
              have h1 := hfix (h (Sum.inl z)) hnot
              have h2 : h (Sum.inl z) = Sum.inl z := h.injective h1
              rw [h2] at hnot
              exact hnot hz)
            exact ⟨w, hw.symm⟩
          · exact ⟨z, hfix (Sum.inl z) hz⟩
        have hmem_symm : ∀ z : X, ∃ w : X, h.symm (Sum.inl z) = Sum.inl w := fun z ↦ by
          by_cases hz : Sum.inl z ∈ U
          · have h1 : h.symm (Sum.inl z) ∈ U := by
              by_contra hnot
              have h2 := hfix (h.symm (Sum.inl z)) hnot
              rw [h.apply_symm_apply] at h2
              rw [← h2] at hnot
              exact hnot hz
            obtain ⟨w, _, hw⟩ := hUW h1
            exact ⟨w, hw.symm⟩
          · have h1 : h (Sum.inl z) = Sum.inl z := hfix (Sum.inl z) hz
            refine ⟨z, ?_⟩
            have h2 := congrArg h.symm h1
            simpa using h2.symm
        choose f hf using hmem_inl
        choose g hg using hmem_symm
        have hfg : LeftInverse g f := fun z ↦
          Sum.inl_injective (by rw [← hg, ← hf, h.symm_apply_apply])
        have hgf : RightInverse g f := fun z ↦
          Sum.inl_injective (by rw [← hf, ← hg, h.apply_symm_apply])
        have hfcont : Continuous f := hinl.continuous_iff.2
          (by convert h.continuous.comp continuous_inl using 1; funext z; exact (hf z).symm)
        have hgcont : Continuous g := hinl.continuous_iff.2
          (by convert h.symm.continuous.comp continuous_inl using 1; funext z; exact (hg z).symm)
        refine ⟨⟨⟨f, g, hfg, hgf⟩, hfcont, hgcont⟩, Sum.inl_injective ((hf a).symm.trans hab),
          fun z hz ↦ Sum.inl_injective ((hf z).symm.trans (hfix (Sum.inl z) hz))⟩
    · refine ⟨fun y W hWo hyW ↦ ?_⟩
      obtain ⟨U, hUo, hyU, hUW, hU⟩ := StronglyLocallyHomogeneousSpace.out (Sum.inr y : X ⊕ Y)
        (Sum.inr '' W) (hinr.isOpenMap W hWo) ⟨y, hyW, rfl⟩
      refine ⟨Sum.inr ⁻¹' U, hUo.preimage continuous_inr, hyU, ?_, ?_⟩
      · intro z hz
        obtain ⟨w, hwW, hweq⟩ := hUW hz
        exact Sum.inr_injective hweq ▸ hwW
      · intro a ha b hb
        obtain ⟨h, hab, hfix⟩ := hU (Sum.inr a) ha (Sum.inr b) hb
        have hmem_inr : ∀ z : Y, ∃ w : Y, h (Sum.inr z) = Sum.inr w := fun z ↦ by
          by_cases hz : Sum.inr z ∈ U
          · obtain ⟨w, _, hw⟩ := hUW (by
              by_contra hnot
              have h1 := hfix (h (Sum.inr z)) hnot
              have h2 : h (Sum.inr z) = Sum.inr z := h.injective h1
              rw [h2] at hnot
              exact hnot hz)
            exact ⟨w, hw.symm⟩
          · exact ⟨z, hfix (Sum.inr z) hz⟩
        have hmem_symm : ∀ z : Y, ∃ w : Y, h.symm (Sum.inr z) = Sum.inr w := fun z ↦ by
          by_cases hz : Sum.inr z ∈ U
          · have h1 : h.symm (Sum.inr z) ∈ U := by
              by_contra hnot
              have h2 := hfix (h.symm (Sum.inr z)) hnot
              rw [h.apply_symm_apply] at h2
              rw [← h2] at hnot
              exact hnot hz
            obtain ⟨w, _, hw⟩ := hUW h1
            exact ⟨w, hw.symm⟩
          · have h1 : h (Sum.inr z) = Sum.inr z := hfix (Sum.inr z) hz
            refine ⟨z, ?_⟩
            have h2 := congrArg h.symm h1
            simpa using h2.symm
        choose f hf using hmem_inr
        choose g hg using hmem_symm
        have hfg : LeftInverse g f := fun z ↦
          Sum.inr_injective (by rw [← hg, ← hf, h.symm_apply_apply])
        have hgf : RightInverse g f := fun z ↦
          Sum.inr_injective (by rw [← hf, ← hg, h.apply_symm_apply])
        have hfcont : Continuous f := hinr.continuous_iff.2
          (by convert h.continuous.comp continuous_inr using 1; funext z; exact (hf z).symm)
        have hgcont : Continuous g := hinr.continuous_iff.2
          (by convert h.symm.continuous.comp continuous_inr using 1; funext z; exact (hg z).symm)
        refine ⟨⟨⟨f, g, hfg, hgf⟩, hfcont, hgcont⟩, Sum.inr_injective ((hf a).symm.trans hab),
          fun z hz ↦ Sum.inr_injective ((hf z).symm.trans (hfix (Sum.inr z) hz))⟩
  · rintro ⟨_, _⟩
    refine ⟨fun z W hWo hzW ↦ ?_⟩
    cases z with
    | inl x =>
      obtain ⟨U, hUo, hxU, hUW, hU⟩ :=
        StronglyLocallyHomogeneousSpace.out x (Sum.inl ⁻¹' W) (hWo.preimage continuous_inl) hzW
      refine ⟨Sum.inl '' U, hinl.isOpenMap U hUo, ⟨x, hxU, rfl⟩,
        image_subset_iff.2 hUW, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨h, hab, hfix⟩ := hU a ha b hb
      refine ⟨sumMapLeft (Y := Y) h, by rw [sumMapLeft_inl, hab], fun w hw ↦ ?_⟩
      cases w with
      | inl x' =>
        have hx' : x' ∉ U := fun hmem ↦ hw ⟨x', hmem, rfl⟩
        rw [sumMapLeft_inl, hfix x' hx']
      | inr y' => rfl
    | inr y =>
      obtain ⟨U, hUo, hyU, hUW, hU⟩ :=
        StronglyLocallyHomogeneousSpace.out y (Sum.inr ⁻¹' W) (hWo.preimage continuous_inr) hzW
      refine ⟨Sum.inr '' U, hinr.isOpenMap U hUo, ⟨y, hyU, rfl⟩,
        image_subset_iff.2 hUW, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨h, hab, hfix⟩ := hU a ha b hb
      refine ⟨sumMapRight (X := X) h, by rw [sumMapRight_inr, hab], fun w hw ↦ ?_⟩
      cases w with
      | inl x' => rfl
      | inr y' =>
        have hy' : y' ∉ U := fun hmem ↦ hw ⟨y', hmem, rfl⟩
        rw [sumMapRight_inr, hfix y' hy']

/-- If both `X` and `Y` have open homeomorphism orbits, so does `X ⊕ Y`. -/
theorem sum_openOrbits [OpenOrbitsSpace X] [OpenOrbitsSpace Y] : OpenOrbitsSpace (X ⊕ Y) := by
  have hinl : IsOpenEmbedding (Sum.inl : X → X ⊕ Y) := IsOpenEmbedding.inl
  have hinr : IsOpenEmbedding (Sum.inr : Y → X ⊕ Y) := IsOpenEmbedding.inr
  refine ⟨fun z ↦ isOpen_iff_mem_nhds.2 fun w ⟨h, hh⟩ ↦ ?_⟩
  cases w with
  | inl x =>
    have hUo : IsOpen (Sum.inl '' {x' : X | ∃ k : X ≃ₜ X, k x = x'}) :=
      hinl.isOpenMap _ (OpenOrbitsSpace.out x)
    refine mem_nhds_iff.2 ⟨_, ?_, hUo, ⟨x, ⟨Homeomorph.refl X, rfl⟩, rfl⟩⟩
    rintro _ ⟨x', ⟨k, rfl⟩, rfl⟩
    exact ⟨h.trans (sumMapLeft (Y := Y) k), by simp [hh]⟩
  | inr y =>
    have hUo : IsOpen (Sum.inr '' {y' : Y | ∃ k : Y ≃ₜ Y, k y = y'}) :=
      hinr.isOpenMap _ (OpenOrbitsSpace.out y)
    refine mem_nhds_iff.2 ⟨_, ?_, hUo, ⟨y, ⟨Homeomorph.refl Y, rfl⟩, rfl⟩⟩
    rintro _ ⟨y', ⟨k, rfl⟩, rfl⟩
    exact ⟨h.trans (sumMapRight (X := X) k), by simp [hh]⟩

/-- If both `X` and `Y` have finitely many homeomorphism orbits, so does `X ⊕ Y`. -/
theorem sum_finitelyManyOrbits [FinitelyManyOrbitsSpace X] [FinitelyManyOrbitsSpace Y] :
    FinitelyManyOrbitsSpace (X ⊕ Y) := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set] at *
  obtain ⟨S₁, hS₁fin, hS₁cov⟩ := ‹∃ S : Set X, _›
  obtain ⟨S₂, hS₂fin, hS₂cov⟩ := ‹∃ S : Set Y, _›
  refine ⟨Sum.inl '' S₁ ∪ Sum.inr '' S₂, (hS₁fin.image _).union (hS₂fin.image _), fun z ↦ ?_⟩
  cases z with
  | inl x =>
    obtain ⟨s, hs, h, hh⟩ := hS₁cov x
    exact ⟨Sum.inl s, Or.inl ⟨s, hs, rfl⟩, sumMapLeft (Y := Y) h, by rw [sumMapLeft_inl, hh]⟩
  | inr y =>
    obtain ⟨s, hs, h, hh⟩ := hS₂cov y
    exact ⟨Sum.inr s, Or.inr ⟨s, hs, rfl⟩, sumMapRight (X := X) h, by rw [sumMapRight_inr, hh]⟩

/-- `FiniteHomeomorphismGroup (X ⊕ Y)` reflects to both summands. -/
theorem sum_finiteHomeo_reflects [FiniteHomeomorphismGroup (X ⊕ Y)] :
    FiniteHomeomorphismGroup X ∧ FiniteHomeomorphismGroup Y := by
  have := FiniteHomeomorphismGroup.out (X := X ⊕ Y)
  exact
    ⟨⟨Finite.of_injective (sumMapLeft (X := X) (Y := Y))
        (sumMapLeft_injective (X := X) (Y := Y))⟩,
     ⟨Finite.of_injective (sumMapRight (X := X) (Y := Y))
        (sumMapRight_injective (X := X) (Y := Y))⟩⟩

/-- `CountableHomeomorphismGroup (X ⊕ Y)` reflects to both summands. -/
theorem sum_countableHomeo_reflects [CountableHomeomorphismGroup (X ⊕ Y)] :
    CountableHomeomorphismGroup X ∧ CountableHomeomorphismGroup Y := by
  have := CountableHomeomorphismGroup.out (X := X ⊕ Y)
  exact ⟨⟨(sumMapLeft_injective (X := X) (Y := Y)).countable⟩,
    ⟨(sumMapRight_injective (X := X) (Y := Y)).countable⟩⟩

/-- `AbelianHomeomorphismGroup (X ⊕ Y)` reflects to both summands. -/
theorem sum_abelian_reflects [AbelianHomeomorphismGroup (X ⊕ Y)] :
    AbelianHomeomorphismGroup X ∧ AbelianHomeomorphismGroup Y := by
  constructor
  · refine ⟨fun f g ↦ sumMapLeft_injective (X := X) (Y := Y) ?_⟩
    have h := AbelianHomeomorphismGroup.out (sumMapLeft (Y := Y) f) (sumMapLeft (Y := Y) g)
    convert h using 1 <;> ext z <;> cases z <;> rfl
  · refine ⟨fun f g ↦ sumMapRight_injective (X := X) (Y := Y) ?_⟩
    have h := AbelianHomeomorphismGroup.out (sumMapRight (X := X) f) (sumMapRight (X := X) g)
    convert h using 1 <;> ext z <;> cases z <;> rfl

/-- `TorsionHomeomorphismGroup (X ⊕ Y)` reflects to both summands. -/
theorem sum_torsion_reflects [TorsionHomeomorphismGroup (X ⊕ Y)] :
    TorsionHomeomorphismGroup X ∧ TorsionHomeomorphismGroup Y := by
  constructor
  · refine ⟨fun f ↦ ?_⟩
    obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out (sumMapLeft (Y := Y) f)
    refine ⟨n, hn, funext fun x ↦ Sum.inl_injective (β := Y) ?_⟩
    have hsemi : Semiconj (Sum.inl : X → X ⊕ Y) (f : X → X) (sumMapLeft (Y := Y) f) :=
      fun _ ↦ rfl
    calc
      Sum.inl ((f : X → X)^[n] x) = (sumMapLeft (Y := Y) f : X ⊕ Y → X ⊕ Y)^[n] (Sum.inl x) :=
        hsemi.iterate_right n x
      _ = Sum.inl x := congrFun hiter (Sum.inl x)
  · refine ⟨fun f ↦ ?_⟩
    obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out (sumMapRight (X := X) f)
    refine ⟨n, hn, funext fun y ↦ Sum.inr_injective (α := X) ?_⟩
    have hsemi : Semiconj (Sum.inr : Y → X ⊕ Y) (f : Y → Y) (sumMapRight (X := X) f) :=
      fun _ ↦ rfl
    calc
      Sum.inr ((f : Y → Y)^[n] y) = (sumMapRight (X := X) f : X ⊕ Y → X ⊕ Y)^[n] (Sum.inr y) :=
        hsemi.iterate_right n y
      _ = Sum.inr y := congrFun hiter (Sum.inr y)

/-- If neither `X` nor `Y` has the homeomorphism fixed-point property, neither does `X ⊕ Y`. -/
theorem sum_not_hfpp_of_both (hX : ¬HomeomorphismFixedPointProperty X)
    (hY : ¬HomeomorphismFixedPointProperty Y) : ¬HomeomorphismFixedPointProperty (X ⊕ Y) := by
  have hx : ∃ f : X ≃ₜ X, ∀ x : X, f x ≠ x := by
    by_contra h; push Not at h; exact hX ⟨h⟩
  have hy : ∃ g : Y ≃ₜ Y, ∀ y : Y, g y ≠ y := by
    by_contra h; push Not at h; exact hY ⟨h⟩
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  intro _
  obtain ⟨z, hz⟩ := HomeomorphismFixedPointProperty.out (f.sumCongr g)
  cases z with
  | inl x => exact hf x (Sum.inl_injective hz)
  | inr y => exact hg y (Sum.inr_injective hz)

/-! ### Invariant-summand product decomposition `Homeo(X ⊕ Y) ≃ Homeo(X) × Homeo(Y)` -/

/-- When every autohomeomorphism of `X ⊕ Y` preserves `range Sum.inl`, `Homeo(X ⊕ Y)` splits as
`Homeo(X) × Homeo(Y)`. -/
noncomputable def sumHomeoEquivProd
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl) :
    ((X ⊕ Y) ≃ₜ (X ⊕ Y)) ≃ (X ≃ₜ X) × (Y ≃ₜ Y) :=
  let hL : ∀ (h : (X ⊕ Y) ≃ₜ (X ⊕ Y)) (x : X), ∃ x' : X, h (Sum.inl x) = Sum.inl x' :=
    fun h x ↦ by
      have : h (Sum.inl x) ∈ range Sum.inl := (hinv h) ▸ ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩
      obtain ⟨x', hx'⟩ := this
      exact ⟨x', hx'.symm⟩
  let hR : ∀ (h : (X ⊕ Y) ≃ₜ (X ⊕ Y)) (y : Y), ∃ y' : Y, h (Sum.inr y) = Sum.inr y' :=
    fun h y ↦ by
      cases hval : h (Sum.inr y) with
      | inl x' =>
        have hmem : Sum.inl x' ∈ h '' range Sum.inl := (hinv h).symm ▸ ⟨x', rfl⟩
        obtain ⟨z, ⟨x, rfl⟩, hzx⟩ := hmem
        have := h.injective (hzx.trans hval.symm)
        exact absurd this Sum.inl_ne_inr
      | inr y' => exact ⟨y', rfl⟩
  let restrictL (h : (X ⊕ Y) ≃ₜ (X ⊕ Y)) : X ≃ₜ X :=
    { toEquiv :=
        { toFun := fun x ↦ (hL h x).choose
          invFun := fun x ↦ (hL h.symm x).choose
          left_inv := fun x ↦ Sum.inl_injective (β := Y) (by
            have h1 := (hL h x).choose_spec
            have h2 := (hL h.symm (hL h x).choose).choose_spec
            rw [← h2, ← h1, h.symm_apply_apply])
          right_inv := fun x ↦ Sum.inl_injective (β := Y) (by
            have h1 := (hL h.symm x).choose_spec
            have h2 := (hL h (hL h.symm x).choose).choose_spec
            rw [← h2, ← h1, h.apply_symm_apply]) }
      continuous_toFun := (IsOpenEmbedding.inl (X := X) (Y := Y)).continuous_iff.2 (by
        convert h.continuous.comp continuous_inl using 1
        funext x
        exact ((hL h x).choose_spec).symm)
      continuous_invFun := (IsOpenEmbedding.inl (X := X) (Y := Y)).continuous_iff.2 (by
        convert h.symm.continuous.comp continuous_inl using 1
        funext x
        exact ((hL h.symm x).choose_spec).symm) }
  let restrictR (h : (X ⊕ Y) ≃ₜ (X ⊕ Y)) : Y ≃ₜ Y :=
    { toEquiv :=
        { toFun := fun y ↦ (hR h y).choose
          invFun := fun y ↦ (hR h.symm y).choose
          left_inv := fun y ↦ Sum.inr_injective (α := X) (by
            have h1 := (hR h y).choose_spec
            have h2 := (hR h.symm (hR h y).choose).choose_spec
            rw [← h2, ← h1, h.symm_apply_apply])
          right_inv := fun y ↦ Sum.inr_injective (α := X) (by
            have h1 := (hR h.symm y).choose_spec
            have h2 := (hR h (hR h.symm y).choose).choose_spec
            rw [← h2, ← h1, h.apply_symm_apply]) }
      continuous_toFun := (IsOpenEmbedding.inr (X := X) (Y := Y)).continuous_iff.2 (by
        convert h.continuous.comp continuous_inr using 1
        funext y
        exact ((hR h y).choose_spec).symm)
      continuous_invFun := (IsOpenEmbedding.inr (X := X) (Y := Y)).continuous_iff.2 (by
        convert h.symm.continuous.comp continuous_inr using 1
        funext y
        exact ((hR h.symm y).choose_spec).symm) }
  { toFun := fun h ↦ (restrictL h, restrictR h)
    invFun := fun p ↦ p.1.sumCongr p.2
    left_inv := fun h ↦ by
      ext z
      cases z with
      | inl x =>
        change Sum.inl (hL h x).choose = h (Sum.inl x)
        exact ((hL h x).choose_spec).symm
      | inr y =>
        change Sum.inr (hR h y).choose = h (Sum.inr y)
        exact ((hR h y).choose_spec).symm
    right_inv := fun ⟨f, g⟩ ↦ by
      apply Prod.ext
      · ext x
        change (hL (f.sumCongr g) x).choose = f x
        exact Sum.inl_injective ((hL (f.sumCongr g) x).choose_spec).symm
      · ext y
        change (hR (f.sumCongr g) y).choose = g y
        exact Sum.inr_injective ((hR (f.sumCongr g) y).choose_spec).symm }

theorem sumHomeoEquivProd_symm_apply
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    (p : (X ≃ₜ X) × (Y ≃ₜ Y)) :
    (sumHomeoEquivProd hinv).symm p = p.1.sumCongr p.2 := by
  rfl

theorem sumHomeoEquivProd_sumCongr
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    (f : X ≃ₜ X) (g : Y ≃ₜ Y) :
    sumHomeoEquivProd hinv (f.sumCongr g) = (f, g) := by
  rw [← sumHomeoEquivProd_symm_apply hinv (f, g)]
  exact (sumHomeoEquivProd hinv).apply_symm_apply (f, g)

/-- Under invariant summands, every autohomeomorphism of `X ⊕ Y` has the form `f.sumCongr g`. -/
theorem sum_exists_sumCongr_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    (h : (X ⊕ Y) ≃ₜ (X ⊕ Y)) :
    ∃ (f : X ≃ₜ X) (g : Y ≃ₜ Y), h = f.sumCongr g :=
  ⟨(sumHomeoEquivProd hinv h).1, (sumHomeoEquivProd hinv h).2, by
    rw [← sumHomeoEquivProd_symm_apply hinv, Equiv.symm_apply_apply]⟩

/-- Under invariant summands, `FiniteHomeomorphismGroup (X ⊕ Y)` holds iff it holds on both. -/
theorem sum_finiteHomeo_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    [FiniteHomeomorphismGroup X] [FiniteHomeomorphismGroup Y] :
    FiniteHomeomorphismGroup (X ⊕ Y) := by
  have := FiniteHomeomorphismGroup.out (X := X)
  have := FiniteHomeomorphismGroup.out (X := Y)
  exact ⟨Finite.of_equiv _ (sumHomeoEquivProd hinv).symm⟩

/-- Under invariant summands, `CountableHomeomorphismGroup (X ⊕ Y)` holds iff it holds on both. -/
theorem sum_countableHomeo_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    [CountableHomeomorphismGroup X] [CountableHomeomorphismGroup Y] :
    CountableHomeomorphismGroup (X ⊕ Y) := by
  have := CountableHomeomorphismGroup.out (X := X)
  have := CountableHomeomorphismGroup.out (X := Y)
  exact ⟨Countable.of_equiv _ (sumHomeoEquivProd hinv).symm⟩

/-- Under invariant summands, `AbelianHomeomorphismGroup (X ⊕ Y)` holds iff it holds on both. -/
theorem sum_abelian_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    [AbelianHomeomorphismGroup X] [AbelianHomeomorphismGroup Y] :
    AbelianHomeomorphismGroup (X ⊕ Y) := by
  refine ⟨fun h₁ h₂ ↦ ?_⟩
  obtain ⟨f₁, g₁, rfl⟩ := sum_exists_sumCongr_of_inv hinv h₁
  obtain ⟨f₂, g₂, rfl⟩ := sum_exists_sumCongr_of_inv hinv h₂
  ext z
  cases z with
  | inl x =>
    have hf := congrArg (fun k : X ≃ₜ X ↦ k x) (AbelianHomeomorphismGroup.out f₁ f₂)
    exact congrArg Sum.inl hf
  | inr y =>
    have hg := congrArg (fun k : Y ≃ₜ Y ↦ k y) (AbelianHomeomorphismGroup.out g₁ g₂)
    exact congrArg Sum.inr hg

/-- Under invariant summands, `TorsionHomeomorphismGroup (X ⊕ Y)` holds iff it holds on both. -/
theorem sum_torsion_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    [TorsionHomeomorphismGroup X] [TorsionHomeomorphismGroup Y] :
    TorsionHomeomorphismGroup (X ⊕ Y) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨f, g, rfl⟩ := sum_exists_sumCongr_of_inv hinv h
  obtain ⟨m, hm, hfm⟩ := TorsionHomeomorphismGroup.out f
  obtain ⟨n, hn, hgn⟩ := TorsionHomeomorphismGroup.out g
  refine ⟨m * n, Nat.mul_pos hm hn, funext fun z ↦ ?_⟩
  cases z with
  | inl x =>
    have hsemi : Semiconj (Sum.inl : X → X ⊕ Y) (f : X → X) (f.sumCongr g) := fun _ ↦ rfl
    rw [← hsemi.iterate_right (m * n) x]
    have h1 : (f : X → X)^[m * n] x = x := by
      rw [Function.iterate_mul, hfm, Function.iterate_id]
      rfl
    exact congrArg Sum.inl h1
  | inr y =>
    have hsemi : Semiconj (Sum.inr : Y → X ⊕ Y) (g : Y → Y) (f.sumCongr g) := fun _ ↦ rfl
    rw [← hsemi.iterate_right (m * n) y]
    have h1 : (g : Y → Y)^[m * n] y = y := by
      rw [mul_comm, Function.iterate_mul, hgn, Function.iterate_id]
      rfl
    exact congrArg Sum.inr h1

/-- Under invariant summands, `HomeomorphismFixedPointProperty (X ⊕ Y)` holds whenever `X` has
it. -/
theorem sum_hfpp_of_left_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    [HomeomorphismFixedPointProperty X] :
    HomeomorphismFixedPointProperty (X ⊕ Y) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨f, g, rfl⟩ := sum_exists_sumCongr_of_inv hinv h
  obtain ⟨x, hx⟩ := HomeomorphismFixedPointProperty.out f
  exact ⟨Sum.inl x, congrArg Sum.inl hx⟩

/-- Under invariant summands, `HomeomorphismFixedPointProperty (X ⊕ Y)` holds whenever `Y` has
it. -/
theorem sum_hfpp_of_right_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    [HomeomorphismFixedPointProperty Y] :
    HomeomorphismFixedPointProperty (X ⊕ Y) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨f, g, rfl⟩ := sum_exists_sumCongr_of_inv hinv h
  obtain ⟨y, hy⟩ := HomeomorphismFixedPointProperty.out g
  exact ⟨Sum.inr y, congrArg Sum.inr hy⟩

/-- Under invariant summands, `RigidSpace (X ⊕ Y)` holds when both `X` and `Y` are rigid. -/
theorem sum_rigid_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    [RigidSpace X] [RigidSpace Y] : RigidSpace (X ⊕ Y) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨f, g, rfl⟩ := sum_exists_sumCongr_of_inv hinv h
  rw [RigidSpace.out f, RigidSpace.out g]
  ext z
  cases z <;> rfl

/-- Under invariant summands with nonempty `X` and `Y`, `X ⊕ Y` is not homogeneous. -/
theorem sum_not_homogeneous_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    [Nonempty X] [Nonempty Y] : ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨h, hh⟩ := HomogeneousSpace.out (Sum.inl x : X ⊕ Y) (Sum.inr y)
  have hmem : Sum.inr y ∈ range (Sum.inl : X → X ⊕ Y) := by
    rw [← hinv h]
    exact ⟨Sum.inl x, ⟨x, rfl⟩, hh⟩
  obtain ⟨x', hx'⟩ := hmem
  exact Sum.inl_ne_inr hx'

/-- Under invariant summands, `FinitelyManyOrbitsSpace (X ⊕ Y)` reflects to both summands. -/
theorem sum_finitelyManyOrbits_reflects_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    [FinitelyManyOrbitsSpace (X ⊕ Y)] :
    FinitelyManyOrbitsSpace X ∧ FinitelyManyOrbitsSpace Y := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set, finitelyManyOrbitsSpace_iff_exists_finite_set]
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set] at ‹FinitelyManyOrbitsSpace (X ⊕ Y)›
  obtain ⟨S, hSfin, hScov⟩ := ‹∃ S : Set (X ⊕ Y), _›
  constructor
  · refine ⟨Sum.inl ⁻¹' S, hSfin.preimage Sum.inl_injective.injOn, fun x ↦ ?_⟩
    obtain ⟨s, hs, h, hh⟩ := hScov (Sum.inl x)
    obtain ⟨f, g, rfl⟩ := sum_exists_sumCongr_of_inv hinv h
    cases s with
    | inl x₀ => exact ⟨x₀, hs, f, Sum.inl_injective hh⟩
    | inr y₀ => exact absurd hh Sum.inr_ne_inl
  · refine ⟨Sum.inr ⁻¹' S, hSfin.preimage Sum.inr_injective.injOn, fun y ↦ ?_⟩
    obtain ⟨s, hs, h, hh⟩ := hScov (Sum.inr y)
    obtain ⟨f, g, rfl⟩ := sum_exists_sumCongr_of_inv hinv h
    cases s with
    | inl x₀ => exact absurd hh Sum.inl_ne_inr
    | inr y₀ => exact ⟨y₀, hs, g, Sum.inr_injective hh⟩

/-- Under invariant summands, `OpenOrbitsSpace (X ⊕ Y)` reflects to both summands. -/
theorem sum_openOrbits_reflects_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    [OpenOrbitsSpace (X ⊕ Y)] :
    OpenOrbitsSpace X ∧ OpenOrbitsSpace Y := by
  constructor
  · refine ⟨fun x ↦ ?_⟩
    have heq : {x' : X | ∃ f : X ≃ₜ X, f x = x'} =
        Sum.inl ⁻¹' {z : X ⊕ Y | ∃ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h (Sum.inl x) = z} := by
      ext x'
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨sumMapLeft (Y := Y) f, rfl⟩
      · rintro ⟨h, hh⟩
        obtain ⟨f, g, rfl⟩ := sum_exists_sumCongr_of_inv hinv h
        exact ⟨f, Sum.inl_injective hh⟩
    rw [heq]
    exact (OpenOrbitsSpace.out (Sum.inl x : X ⊕ Y)).preimage continuous_inl
  · refine ⟨fun y ↦ ?_⟩
    have heq : {y' : Y | ∃ g : Y ≃ₜ Y, g y = y'} =
        Sum.inr ⁻¹' {z : X ⊕ Y | ∃ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h (Sum.inr y) = z} := by
      ext y'
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨sumMapRight (X := X) g, rfl⟩
      · rintro ⟨h, hh⟩
        obtain ⟨f, g, rfl⟩ := sum_exists_sumCongr_of_inv hinv h
        exact ⟨g, Sum.inr_injective hh⟩
    rw [heq]
    exact (OpenOrbitsSpace.out (Sum.inr y : X ⊕ Y)).preimage continuous_inr

/-- Under invariant summands, `CompactOpenHomeoGroup (X ⊕ Y)` holds when it holds on both `X`
and `Y`. -/
theorem sum_compactOpenHomeoGroup_of_inv
    (hinv : ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl)
    [CompactOpenHomeoGroup X] [CompactOpenHomeoGroup Y] :
    CompactOpenHomeoGroup (X ⊕ Y) := by
  have hinl : IsOpenEmbedding (Sum.inl : X → X ⊕ Y) := IsOpenEmbedding.inl
  have hinr : IsOpenEmbedding (Sum.inr : Y → X ⊕ Y) := IsOpenEmbedding.inr
  let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  let : TopologicalSpace (Y ≃ₜ Y) := compactOpenHomeoTopology Y
  let : TopologicalSpace ((X ⊕ Y) ≃ₜ (X ⊕ Y)) := compactOpenHomeoTopology (X ⊕ Y)
  have hprojL : Continuous (fun h : (X ⊕ Y) ≃ₜ (X ⊕ Y) ↦ (sumHomeoEquivProd hinv h).1) := by
    rw [continuous_induced_rng]
    change Continuous (fun h : (X ⊕ Y) ≃ₜ (X ⊕ Y) ↦ (sumHomeoEquivProd hinv h).1.asContinuousMap)
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hK, U, hUo, rfl⟩
    have heq : (fun h : (X ⊕ Y) ≃ₜ (X ⊕ Y) ↦ (sumHomeoEquivProd hinv h).1.asContinuousMap) ⁻¹'
          {f : C(X, X) | MapsTo f K U} =
        Homeomorph.asContinuousMap ⁻¹'
          {k : C(X ⊕ Y, X ⊕ Y) | MapsTo k (Sum.inl '' K) (Sum.inl '' U)} := by
      ext h
      obtain ⟨f, g, rfl⟩ := sum_exists_sumCongr_of_inv hinv h
      have h1 : (sumHomeoEquivProd hinv (f.sumCongr g)).1 = f := by
        rw [sumHomeoEquivProd_sumCongr]
      simp only [mem_preimage, mem_ofPred_eq, h1, MapsTo, Homeomorph.coe_asContinuousMap]
      constructor
      · rintro hf _ ⟨x, hxK, rfl⟩
        exact ⟨f x, hf hxK, rfl⟩
      · intro hf x hxK
        obtain ⟨u, huU, huf⟩ := hf ⟨x, hxK, rfl⟩
        exact (Sum.inl_injective huf) ▸ huU
    rw [heq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo (hK.image continuous_inl)
      (hinl.isOpenMap U hUo)).preimage continuous_induced_dom
  have hprojR : Continuous (fun h : (X ⊕ Y) ≃ₜ (X ⊕ Y) ↦ (sumHomeoEquivProd hinv h).2) := by
    rw [continuous_induced_rng]
    change Continuous (fun h : (X ⊕ Y) ≃ₜ (X ⊕ Y) ↦ (sumHomeoEquivProd hinv h).2.asContinuousMap)
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hK, U, hUo, rfl⟩
    have heq : (fun h : (X ⊕ Y) ≃ₜ (X ⊕ Y) ↦ (sumHomeoEquivProd hinv h).2.asContinuousMap) ⁻¹'
          {g : C(Y, Y) | MapsTo g K U} =
        Homeomorph.asContinuousMap ⁻¹'
          {k : C(X ⊕ Y, X ⊕ Y) | MapsTo k (Sum.inr '' K) (Sum.inr '' U)} := by
      ext h
      obtain ⟨f, g, rfl⟩ := sum_exists_sumCongr_of_inv hinv h
      have h2 : (sumHomeoEquivProd hinv (f.sumCongr g)).2 = g := by
        rw [sumHomeoEquivProd_sumCongr]
      simp only [mem_preimage, mem_ofPred_eq, h2, MapsTo, Homeomorph.coe_asContinuousMap]
      constructor
      · rintro hg _ ⟨y, hyK, rfl⟩
        exact ⟨g y, hg hyK, rfl⟩
      · intro hg y hyK
        obtain ⟨u, huU, hug⟩ := hg ⟨y, hyK, rfl⟩
        exact (Sum.inr_injective hug) ▸ huU
    rw [heq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo (hK.image continuous_inr)
      (hinr.isOpenMap U hUo)).preimage continuous_induced_dom
  have hsumCongr_cont : Continuous (fun p : (X ≃ₜ X) × (Y ≃ₜ Y) ↦ p.1.sumCongr p.2) := by
    rw [continuous_induced_rng]
    change Continuous (fun p : (X ≃ₜ X) × (Y ≃ₜ Y) ↦ (p.1.sumCongr p.2).asContinuousMap)
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hK, U, hUo, rfl⟩
    have hK1 : IsCompact (Sum.inl ⁻¹' K) :=
      IsClosedEmbedding.inl.isCompact_preimage hK
    have hK2 : IsCompact (Sum.inr ⁻¹' K) :=
      IsClosedEmbedding.inr.isCompact_preimage hK
    have hU1 : IsOpen (Sum.inl ⁻¹' U) := hUo.preimage continuous_inl
    have hU2 : IsOpen (Sum.inr ⁻¹' U) := hUo.preimage continuous_inr
    have heq : (fun p : (X ≃ₜ X) × (Y ≃ₜ Y) ↦ (p.1.sumCongr p.2).asContinuousMap) ⁻¹'
          {k : C(X ⊕ Y, X ⊕ Y) | MapsTo k K U} =
        (Homeomorph.asContinuousMap ⁻¹'
          {f : C(X, X) | MapsTo f (Sum.inl ⁻¹' K) (Sum.inl ⁻¹' U)}) ×ˢ
        (Homeomorph.asContinuousMap ⁻¹'
          {g : C(Y, Y) | MapsTo g (Sum.inr ⁻¹' K) (Sum.inr ⁻¹' U)}) := by
      ext ⟨f, g⟩
      simp only [mem_preimage, mem_ofPred_eq, mem_prod, MapsTo, Homeomorph.coe_asContinuousMap]
      constructor
      · intro h
        exact ⟨fun x hx ↦ h hx, fun y hy ↦ h hy⟩
      · rintro ⟨hf, hg⟩ z hz
        cases z with
        | inl x => exact hf hz
        | inr y => exact hg hz
    rw [heq]
    exact ((ContinuousMap.isOpen_setOfPred_mapsTo hK1 hU1).preimage continuous_induced_dom).prod
      ((ContinuousMap.isOpen_setOfPred_mapsTo hK2 hU2).preimage continuous_induced_dom)
  refine ⟨?_, ?_⟩
  · have hcomp : Continuous (fun q : ((X ⊕ Y) ≃ₜ (X ⊕ Y)) × ((X ⊕ Y) ≃ₜ (X ⊕ Y)) ↦
        ((sumHomeoEquivProd hinv q.1).1.trans (sumHomeoEquivProd hinv q.2).1).sumCongr
        ((sumHomeoEquivProd hinv q.1).2.trans (sumHomeoEquivProd hinv q.2).2)) :=
      hsumCongr_cont.comp <|
        (CompactOpenHomeoGroup.continuous_comp.comp
          ((hprojL.comp continuous_fst).prodMk (hprojL.comp continuous_snd))).prodMk
        (CompactOpenHomeoGroup.continuous_comp.comp
          ((hprojR.comp continuous_fst).prodMk (hprojR.comp continuous_snd)))
    convert hcomp using 1
    funext ⟨h₁, h₂⟩
    obtain ⟨f₁, g₁, rfl⟩ := sum_exists_sumCongr_of_inv hinv h₁
    obtain ⟨f₂, g₂, rfl⟩ := sum_exists_sumCongr_of_inv hinv h₂
    rw [sumHomeoEquivProd_sumCongr, sumHomeoEquivProd_sumCongr]
    ext z
    cases z <;> rfl
  · have hsymm : Continuous (fun h : (X ⊕ Y) ≃ₜ (X ⊕ Y) ↦
        (sumHomeoEquivProd hinv h).1.symm.sumCongr (sumHomeoEquivProd hinv h).2.symm) :=
      hsumCongr_cont.comp <|
        (CompactOpenHomeoGroup.continuous_symm.comp hprojL).prodMk
        (CompactOpenHomeoGroup.continuous_symm.comp hprojR)
    convert hsymm using 1
    funext h
    obtain ⟨f, g, rfl⟩ := sum_exists_sumCongr_of_inv hinv h
    rw [sumHomeoEquivProd_sumCongr]
    ext z
    cases z <;> rfl

/-- Helper: any preconnected subset of `X ⊕ Y` lies entirely in `range Sum.inl` or
`range Sum.inr`. -/
private theorem isPreconnected_sum_subset_inl_or_inr {s : Set (X ⊕ Y)} (hs : IsPreconnected s) :
    s ⊆ range Sum.inl ∨ s ⊆ range Sum.inr := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  obtain ⟨a, ha, ha_not⟩ := not_subset.1 h1
  obtain ⟨b, hb, hb_not⟩ := not_subset.1 h2
  have hcov : s ⊆ range Sum.inl ∪ range Sum.inr := fun z _ ↦ by
    cases z with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩
  have ha_inr : a ∈ range Sum.inr := by
    cases a with
    | inl x => exact absurd ⟨x, rfl⟩ ha_not
    | inr y => exact ⟨y, rfl⟩
  have hb_inl : b ∈ range Sum.inl := by
    cases b with
    | inl x => exact ⟨x, rfl⟩
    | inr y => exact absurd ⟨y, rfl⟩ hb_not
  obtain ⟨z, _, ⟨x, hx⟩, ⟨y, hy⟩⟩ :=
    hs (range Sum.inl) (range Sum.inr) IsOpenEmbedding.inl.isOpen_range
      IsOpenEmbedding.inr.isOpen_range hcov ⟨b, hb, hb_inl⟩ ⟨a, ha, ha_inr⟩
  exact Sum.inl_ne_inr (hx.trans hy.symm)

/-- When `X` and `Y` are nonempty connected and non-homeomorphic, every autohomeomorphism of
`X ⊕ Y` preserves `range Sum.inl`. -/
theorem sum_preserves_inl_of_connected_not_homeomorph
    [PreconnectedSpace X] [PreconnectedSpace Y] [Nonempty X] [Nonempty Y]
    (hneq : IsEmpty (X ≃ₜ Y)) (h : (X ⊕ Y) ≃ₜ (X ⊕ Y)) :
    h '' range Sum.inl = range Sum.inl := by
  have hconnL : IsPreconnected (h '' range (Sum.inl : X → X ⊕ Y)) := by
    rw [← Set.image_univ]
    exact (isPreconnected_univ.image Sum.inl continuous_inl.continuousOn).image h
      h.continuous.continuousOn
  have hconnR : IsPreconnected (h '' range (Sum.inr : Y → X ⊕ Y)) := by
    rw [← Set.image_univ]
    exact (isPreconnected_univ.image Sum.inr continuous_inr.continuousOn).image h
      h.continuous.continuousOn
  rcases isPreconnected_sum_subset_inl_or_inr hconnL with hL | hR
  · apply Subset.antisymm hL
    rintro _ ⟨x, rfl⟩
    rcases isPreconnected_sum_subset_inl_or_inr hconnR with hRL | hRR
    · exfalso
      obtain ⟨y⟩ := ‹Nonempty Y›
      obtain ⟨z, hz⟩ : ∃ z, h z = Sum.inr y := ⟨h.symm (Sum.inr y), h.apply_symm_apply _⟩
      cases z with
      | inl x' =>
        obtain ⟨x'', hx''⟩ := hL ⟨Sum.inl x', ⟨x', rfl⟩, hz⟩
        exact Sum.inl_ne_inr hx''
      | inr y' =>
        obtain ⟨x'', hx''⟩ := hRL ⟨Sum.inr y', ⟨y', rfl⟩, hz⟩
        exact Sum.inl_ne_inr hx''
    · cases hval : h.symm (Sum.inl x) with
      | inl x₀ => exact ⟨Sum.inl x₀, ⟨x₀, rfl⟩, by rw [← hval, h.apply_symm_apply]⟩
      | inr y₀ =>
        exfalso
        have hmem : h (Sum.inr y₀) ∈ range Sum.inr := hRR ⟨Sum.inr y₀, ⟨y₀, rfl⟩, rfl⟩
        rw [← hval, h.apply_symm_apply] at hmem
        obtain ⟨y', hy'⟩ := hmem
        exact Sum.inr_ne_inl hy'
  · exfalso
    have hRL : h '' range (Sum.inr : Y → X ⊕ Y) ⊆ range Sum.inl := by
      rcases isPreconnected_sum_subset_inl_or_inr hconnR with hRL | hRR
      · exact hRL
      · exfalso
        obtain ⟨x⟩ := ‹Nonempty X›
        obtain ⟨z, hz⟩ : ∃ z, h z = Sum.inl x := ⟨h.symm (Sum.inl x), h.apply_symm_apply _⟩
        cases z with
        | inl x' =>
          obtain ⟨y', hy'⟩ := hR ⟨Sum.inl x', ⟨x', rfl⟩, hz⟩
          exact Sum.inr_ne_inl hy'
        | inr y' =>
          obtain ⟨y', hy'⟩ := hRR ⟨Sum.inr y', ⟨y', rfl⟩, hz⟩
          exact Sum.inr_ne_inl hy'
    have hf_ex : ∀ x : X, ∃ y : Y, h (Sum.inl x) = Sum.inr y := fun x ↦ by
      obtain ⟨y, hy⟩ := hR ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩
      exact ⟨y, hy.symm⟩
    have hg_ex : ∀ y : Y, ∃ x : X, h.symm (Sum.inr y) = Sum.inl x := fun y ↦ by
      cases hval : h.symm (Sum.inr y) with
      | inl x => exact ⟨x, rfl⟩
      | inr y' =>
        exfalso
        have hmem : h (Sum.inr y') ∈ range Sum.inl := hRL ⟨Sum.inr y', ⟨y', rfl⟩, rfl⟩
        rw [← hval, h.apply_symm_apply] at hmem
        obtain ⟨x', hx'⟩ := hmem
        exact Sum.inl_ne_inr hx'
    choose f hf using hf_ex
    choose g hg using hg_ex
    have hinl : IsOpenEmbedding (Sum.inl : X → X ⊕ Y) := IsOpenEmbedding.inl
    have hinr : IsOpenEmbedding (Sum.inr : Y → X ⊕ Y) := IsOpenEmbedding.inr
    have he : X ≃ₜ Y :=
      { toEquiv :=
          ⟨f, g,
            fun x ↦ Sum.inl_injective (by rw [← hg, ← hf, h.symm_apply_apply]),
            fun y ↦ Sum.inr_injective (by rw [← hf, ← hg, h.apply_symm_apply])⟩
        continuous_toFun := hinr.continuous_iff.2
          (by convert h.continuous.comp continuous_inl using 1; funext x; exact (hf x).symm)
        continuous_invFun := hinl.continuous_iff.2
          (by convert h.symm.continuous.comp continuous_inr using 1; funext y; exact (hg y).symm) }
    exact hneq.false he

/-- When `X` is connected with at least two points and `Y` is totally disconnected, every
autohomeomorphism of `X ⊕ Y` preserves `range Sum.inl`. -/
theorem sum_preserves_inl_of_connected_nontrivial_totallyDisconnected
    [PreconnectedSpace X] [Nontrivial X] [TotallyDisconnectedSpace Y]
    (h : (X ⊕ Y) ≃ₜ (X ⊕ Y)) :
    h '' range Sum.inl = range Sum.inl := by
  have hinr : IsOpenEmbedding (Sum.inr : Y → X ⊕ Y) := IsOpenEmbedding.inr
  have hnot_into_inr : ∀ k : (X ⊕ Y) ≃ₜ (X ⊕ Y),
      ¬(k '' range (Sum.inl : X → X ⊕ Y) ⊆ range Sum.inr) := fun k hR ↦ by
    obtain ⟨x₁, x₂, hne⟩ := ‹Nontrivial X›
    have hcont : Continuous (fun x : X ↦ (hR ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩).choose) :=
      hinr.continuous_iff.2 (by
        convert k.continuous.comp continuous_inl using 1
        funext x
        exact (hR ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩).choose_spec)
    let φ : X → Y := fun x ↦ (hR ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩).choose
    have hpreY : IsPreconnected (φ '' univ) := isPreconnected_univ.image φ hcont.continuousOn
    have hsub : (φ '' univ).Subsingleton :=
      TotallyDisconnectedSpace.isTotallyDisconnected_univ (φ '' univ) (subset_univ _) hpreY
    have hφ12 : φ x₁ = φ x₂ := hsub ⟨x₁, mem_univ _, rfl⟩ ⟨x₂, mem_univ _, rfl⟩
    have h12 : k (Sum.inl x₁) = k (Sum.inl x₂) := by
      have s1 : Sum.inr (φ x₁) = k (Sum.inl x₁) := (hR ⟨Sum.inl x₁, ⟨x₁, rfl⟩, rfl⟩).choose_spec
      have s2 : Sum.inr (φ x₂) = k (Sum.inl x₂) := (hR ⟨Sum.inl x₂, ⟨x₂, rfl⟩, rfl⟩).choose_spec
      rw [← s1, ← s2, hφ12]
    exact hne (Sum.inl_injective (k.injective h12))
  have hL : h '' range (Sum.inl : X → X ⊕ Y) ⊆ range Sum.inl := by
    have hconn : IsPreconnected (h '' range (Sum.inl : X → X ⊕ Y)) := by
      rw [← Set.image_univ]
      exact (isPreconnected_univ.image Sum.inl continuous_inl.continuousOn).image h
        h.continuous.continuousOn
    exact (isPreconnected_sum_subset_inl_or_inr hconn).resolve_right (hnot_into_inr h)
  have hL' : h.symm '' range (Sum.inl : X → X ⊕ Y) ⊆ range Sum.inl := by
    have hconn : IsPreconnected (h.symm '' range (Sum.inl : X → X ⊕ Y)) := by
      rw [← Set.image_univ]
      exact (isPreconnected_univ.image Sum.inl continuous_inl.continuousOn).image h.symm
        h.symm.continuous.continuousOn
    exact (isPreconnected_sum_subset_inl_or_inr hconn).resolve_right (hnot_into_inr h.symm)
  apply Subset.antisymm hL
  rintro _ ⟨x, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hL' ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩
  exact ⟨Sum.inl x₀, ⟨x₀, rfl⟩, by rw [hx₀, h.apply_symm_apply]⟩

/-! ### Product transfers (`X × Y`) -/

/-- If both `X` and `Y` have finitely many homeomorphism orbits, so does `X × Y`. -/
theorem prod_finitelyManyOrbits [FinitelyManyOrbitsSpace X] [FinitelyManyOrbitsSpace Y] :
    FinitelyManyOrbitsSpace (X × Y) := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set] at *
  obtain ⟨S₁, hS₁fin, hS₁cov⟩ := ‹∃ S : Set X, _›
  obtain ⟨S₂, hS₂fin, hS₂cov⟩ := ‹∃ S : Set Y, _›
  refine ⟨S₁ ×ˢ S₂, hS₁fin.prod hS₂fin, fun ⟨x, y⟩ ↦ ?_⟩
  obtain ⟨s₁, hs₁, h₁, hh₁⟩ := hS₁cov x
  obtain ⟨s₂, hs₂, h₂, hh₂⟩ := hS₂cov y
  exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, h₁.prodCongr h₂, Prod.ext hh₁ hh₂⟩

/-- If both `X` and `Y` have open homeomorphism orbits, so does `X × Y`. -/
theorem prod_openOrbits [OpenOrbitsSpace X] [OpenOrbitsSpace Y] : OpenOrbitsSpace (X × Y) := by
  refine ⟨fun ⟨x, y⟩ ↦ isOpen_iff_mem_nhds.2 fun ⟨x', y'⟩ ⟨h, hh⟩ ↦ ?_⟩
  have hUo : IsOpen ({u : X | ∃ f : X ≃ₜ X, f x' = u} ×ˢ {v : Y | ∃ g : Y ≃ₜ Y, g y' = v}) :=
    (OpenOrbitsSpace.out x').prod (OpenOrbitsSpace.out y')
  refine mem_nhds_iff.2 ⟨_, ?_, hUo, ⟨⟨Homeomorph.refl X, rfl⟩, ⟨Homeomorph.refl Y, rfl⟩⟩⟩
  rintro ⟨u, v⟩ ⟨⟨f, rfl⟩, ⟨g, rfl⟩⟩
  exact ⟨h.trans (f.prodCongr g), by simp [hh]⟩

/-- Embed `Homeo(X)` into `Homeo(X × Y)` via `f ↦ f.prodCongr (refl Y)`. -/
def prodMapLeft (f : X ≃ₜ X) : (X × Y) ≃ₜ (X × Y) :=
  f.prodCongr (Homeomorph.refl Y)

/-- Embed `Homeo(Y)` into `Homeo(X × Y)` via `g ↦ (refl X).prodCongr g`. -/
def prodMapRight (g : Y ≃ₜ Y) : (X × Y) ≃ₜ (X × Y) :=
  (Homeomorph.refl X).prodCongr g

theorem prodMapLeft_injective [Nonempty Y] : Injective (prodMapLeft (X := X) (Y := Y)) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  intro f g h
  ext x
  have := congrArg (fun k : (X × Y) ≃ₜ (X × Y) ↦ (k (x, y₀)).1) h
  simpa [prodMapLeft] using this

theorem prodMapRight_injective [Nonempty X] : Injective (prodMapRight (X := X) (Y := Y)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro f g h
  ext y
  have := congrArg (fun k : (X × Y) ≃ₜ (X × Y) ↦ (k (x₀, y)).2) h
  simpa [prodMapRight] using this

/-- `FiniteHomeomorphismGroup (X × Y)` reflects to both factors when both are nonempty. -/
theorem prod_finiteHomeo_reflects [Nonempty X] [Nonempty Y] [FiniteHomeomorphismGroup (X × Y)] :
    FiniteHomeomorphismGroup X ∧ FiniteHomeomorphismGroup Y := by
  have := FiniteHomeomorphismGroup.out (X := X × Y)
  exact ⟨⟨Finite.of_injective (prodMapLeft (X := X) (Y := Y))
      (prodMapLeft_injective (X := X) (Y := Y))⟩,
    ⟨Finite.of_injective (prodMapRight (X := X) (Y := Y))
      (prodMapRight_injective (X := X) (Y := Y))⟩⟩

/-- `CountableHomeomorphismGroup (X × Y)` reflects to both factors when both are nonempty. -/
theorem prod_countableHomeo_reflects [Nonempty X] [Nonempty Y]
    [CountableHomeomorphismGroup (X × Y)] :
    CountableHomeomorphismGroup X ∧ CountableHomeomorphismGroup Y := by
  have := CountableHomeomorphismGroup.out (X := X × Y)
  exact ⟨⟨(prodMapLeft_injective (X := X) (Y := Y)).countable⟩,
    ⟨(prodMapRight_injective (X := X) (Y := Y)).countable⟩⟩

/-- `AbelianHomeomorphismGroup (X × Y)` reflects to both factors when both are nonempty. -/
theorem prod_abelian_reflects [Nonempty X] [Nonempty Y] [AbelianHomeomorphismGroup (X × Y)] :
    AbelianHomeomorphismGroup X ∧ AbelianHomeomorphismGroup Y := by
  constructor
  · refine ⟨fun f g ↦ prodMapLeft_injective (X := X) (Y := Y) ?_⟩
    have h := AbelianHomeomorphismGroup.out (prodMapLeft (Y := Y) f) (prodMapLeft (Y := Y) g)
    convert h using 1 <;> ext ⟨x, y⟩ <;> rfl
  · refine ⟨fun f g ↦ prodMapRight_injective (X := X) (Y := Y) ?_⟩
    have h := AbelianHomeomorphismGroup.out (prodMapRight (X := X) f) (prodMapRight (X := X) g)
    convert h using 1 <;> ext ⟨x, y⟩ <;> rfl

/-- `TorsionHomeomorphismGroup (X × Y)` reflects to both factors when both are nonempty. -/
theorem prod_torsion_reflects [Nonempty X] [Nonempty Y] [TorsionHomeomorphismGroup (X × Y)] :
    TorsionHomeomorphismGroup X ∧ TorsionHomeomorphismGroup Y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  constructor
  · refine ⟨fun f ↦ ?_⟩
    obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out (prodMapLeft (Y := Y) f)
    refine ⟨n, hn, funext fun x ↦ ?_⟩
    have hsemi : Semiconj (fun a : X ↦ (a, y₀)) (f : X → X) (prodMapLeft (Y := Y) f) :=
      fun _ ↦ rfl
    have h1 := congrArg Prod.fst ((hsemi.iterate_right n x).trans (congrFun hiter (x, y₀)))
    exact h1
  · refine ⟨fun g ↦ ?_⟩
    obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out (prodMapRight (X := X) g)
    refine ⟨n, hn, funext fun y ↦ ?_⟩
    have hsemi : Semiconj (fun b : Y ↦ (x₀, b)) (g : Y → Y) (prodMapRight (X := X) g) :=
      fun _ ↦ rfl
    have h1 := congrArg Prod.snd ((hsemi.iterate_right n y).trans (congrFun hiter (x₀, y)))
    exact h1

/-- `HomeomorphismFixedPointProperty (X × Y)` unconditionally reflects to both factors. -/
theorem prod_hfpp_reflects [HomeomorphismFixedPointProperty (X × Y)] :
    HomeomorphismFixedPointProperty X ∧ HomeomorphismFixedPointProperty Y := by
  constructor
  · refine ⟨fun f ↦ ?_⟩
    obtain ⟨⟨x, _⟩, hxy⟩ := HomeomorphismFixedPointProperty.out (prodMapLeft (Y := Y) f)
    exact ⟨x, congrArg Prod.fst hxy⟩
  · refine ⟨fun g ↦ ?_⟩
    obtain ⟨⟨_, y⟩, hxy⟩ := HomeomorphismFixedPointProperty.out (prodMapRight (X := X) g)
    exact ⟨y, congrArg Prod.snd hxy⟩

/-! ### Countable power (`ℕ → X`) obstructions -/

/-- Coordinate permutation homeomorphism of `ℕ → X`: `(coordPermHomeo σ f) i = f (σ i)`. -/
def coordPermHomeo (σ : Equiv.Perm ℕ) : (ℕ → X) ≃ₜ (ℕ → X) where
  toEquiv :=
    { toFun := fun f i ↦ f (σ i)
      invFun := fun f i ↦ f (σ.symm i)
      left_inv := fun f ↦ funext fun i ↦ by simp
      right_inv := fun f ↦ funext fun i ↦ by simp }
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (σ i)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (σ.symm i)

/-- For any space `X` with at least two points, `ℕ → X` has uncountable homeomorphism group. -/
theorem countablePower_not_countableHomeo [Nontrivial X] :
    ¬CountableHomeomorphismGroup (ℕ → X) := by
  obtain ⟨a, b, hab⟩ := ‹Nontrivial X›
  intro _
  have := CountableHomeomorphismGroup.out (X := ℕ → X)
  classical
  let swapPerm (f : ℕ → Bool) : Equiv.Perm ℕ :=
    { toFun := fun k ↦ if f (k / 2) then (if k % 2 = 0 then k + 1 else k - 1) else k
      invFun := fun k ↦ if f (k / 2) then (if k % 2 = 0 then k + 1 else k - 1) else k
      left_inv := fun k ↦ by
        by_cases hfk : f (k / 2) = true
        · by_cases hmod : k % 2 = 0
          · have hdiv : (k + 1) / 2 = k / 2 := by omega
            have hmod' : (k + 1) % 2 ≠ 0 := by omega
            simp [hfk, hmod, hdiv, hmod']
          · have hdiv : (k - 1) / 2 = k / 2 := by omega
            have hmod' : (k - 1) % 2 = 0 := by omega
            have hkpos : 1 ≤ k := by omega
            simp [hfk, hmod, hdiv, hmod', Nat.sub_add_cancel hkpos]
        · simp [hfk]
      right_inv := fun k ↦ by
        by_cases hfk : f (k / 2) = true
        · by_cases hmod : k % 2 = 0
          · have hdiv : (k + 1) / 2 = k / 2 := by omega
            have hmod' : (k + 1) % 2 ≠ 0 := by omega
            simp [hfk, hmod, hdiv, hmod']
          · have hdiv : (k - 1) / 2 = k / 2 := by omega
            have hmod' : (k - 1) % 2 = 0 := by omega
            have hkpos : 1 ≤ k := by omega
            simp [hfk, hmod, hdiv, hmod', Nat.sub_add_cancel hkpos]
        · simp [hfk] }
  let φ : (ℕ → Bool) → ((ℕ → X) ≃ₜ (ℕ → X)) := fun f ↦ coordPermHomeo (swapPerm f)
  have hφ : Injective φ := by
    intro f g hfg
    funext n
    let seq : ℕ → X := fun k ↦ if k = 2 * n then a else b
    have hpt := congrFun (congrArg (fun h : (ℕ → X) ≃ₜ (ℕ → X) ↦ h seq) hfg) (2 * n)
    have hdiv : (2 * n) / 2 = n := by omega
    have hmod : (2 * n) % 2 = 0 := by omega
    have h1 : φ f seq (2 * n) = if f n then b else a := by
      change seq (swapPerm f (2 * n)) = _
      simp only [swapPerm, Equiv.coe_fn_mk, hdiv, hmod, ↓reduceIte, seq]
      cases hf : f n <;> simp
    have h2 : φ g seq (2 * n) = if g n then b else a := by
      change seq (swapPerm g (2 * n)) = _
      simp only [swapPerm, Equiv.coe_fn_mk, hdiv, hmod, ↓reduceIte, seq]
      cases hg : g n <;> simp
    rw [h1, h2] at hpt
    cases hf : f n <;> cases hg : g n
    · rfl
    · simp only [hf, hg, ↓reduceIte, Bool.false_eq_true] at hpt
      exact absurd hpt hab
    · simp only [hf, hg, ↓reduceIte, Bool.false_eq_true] at hpt
      exact absurd hpt hab.symm
    · rfl
  have : Countable (ℕ → Bool) := hφ.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  have hnn := congrFun hn n
  cases hb : g n n <;> simp [hb] at hnn

/-- For any space `X` with at least two points, `ℕ → X` does not have a torsion homeomorphism
group. -/
theorem countablePower_not_torsion [Nontrivial X] : ¬TorsionHomeomorphismGroup (ℕ → X) := by
  obtain ⟨a, b, hab⟩ := ‹Nontrivial X›
  intro _
  let σ : Equiv.Perm ℕ :=
    Equiv.intEquivNat.symm.trans ((Equiv.addRight (1 : ℤ)).trans Equiv.intEquivNat)
  let h : (ℕ → X) ≃ₜ (ℕ → X) := coordPermHomeo σ
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out h
  classical
  let seq : ℕ → X := fun k ↦ if k = Equiv.intEquivNat (0 : ℤ) then a else b
  have hpow : ∀ (m : ℕ) (k : ℕ), (h : (ℕ → X) → (ℕ → X))^[m] seq k = seq ((σ : ℕ → ℕ)^[m] k) := by
    intro m
    induction m with
    | zero => intro k; rfl
    | succ m ih =>
      intro k
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      change (h : (ℕ → X) → (ℕ → X))^[m] seq (σ k) = _
      exact ih (σ k)
  have hσ_step : ∀ z : ℤ, σ (Equiv.intEquivNat z) = Equiv.intEquivNat (z + 1) := fun z ↦ by
    simp [σ]
  have hσ_pow : ∀ (m : ℕ) (z : ℤ),
      (σ : ℕ → ℕ)^[m] (Equiv.intEquivNat z) = Equiv.intEquivNat (z + m) := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', ih, hσ_step]
      push_cast
      ring_nf
  have h0 := congrFun (congrFun hiter seq) (Equiv.intEquivNat (0 : ℤ))
  rw [hpow n, hσ_pow n 0] at h0
  have hne : Equiv.intEquivNat (0 + (n : ℤ)) ≠ Equiv.intEquivNat (0 : ℤ) := by
    intro heq
    have := Equiv.intEquivNat.injective heq
    omega
  simp only [id_eq, seq, hne, ↓reduceIte] at h0
  exact hab h0.symm

/-- For any space `X` with at least two points, `ℕ → X` does not have an abelian homeomorphism
group. -/
theorem countablePower_not_abelian [Nontrivial X] : ¬AbelianHomeomorphismGroup (ℕ → X) := by
  obtain ⟨a, b, hab⟩ := ‹Nontrivial X›
  intro _
  let h₁ : (ℕ → X) ≃ₜ (ℕ → X) := coordPermHomeo (Equiv.swap 0 1)
  let h₂ : (ℕ → X) ≃ₜ (ℕ → X) := coordPermHomeo (Equiv.swap 0 2)
  classical
  let seq : ℕ → X := fun k ↦ if k = 1 then a else b
  have hcomm := congrFun (congrArg (fun k : (ℕ → X) ≃ₜ (ℕ → X) ↦ k seq)
    (AbelianHomeomorphismGroup.out h₁ h₂)) 0
  have h1 : (h₁.trans h₂) seq 0 = b := by
    change seq (Equiv.swap 0 1 (Equiv.swap 0 2 0)) = b
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    simp [seq]
  have h2 : (h₂.trans h₁) seq 0 = a := by
    change seq (Equiv.swap 0 2 (Equiv.swap 0 1 0)) = a
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    simp [seq]
  rw [h1, h2] at hcomm
  exact hab hcomm.symm

/-- For any space `X` with at least two points, `ℕ → X` is not uniquely homogeneous. -/
theorem countablePower_not_uniquelyHomogeneous [Nontrivial X] :
    ¬UniquelyHomogeneousSpace (ℕ → X) := by
  obtain ⟨a, b, hab⟩ := ‹Nontrivial X›
  intro _
  let h : (ℕ → X) ≃ₜ (ℕ → X) := coordPermHomeo (Equiv.swap 0 1)
  let c : ℕ → X := fun _ ↦ a
  have hc : h c = c := rfl
  obtain ⟨_, _, huniq⟩ := UniquelyHomogeneousSpace.out c c
  have heq : h = Homeomorph.refl (ℕ → X) :=
    (huniq h hc).trans (huniq (Homeomorph.refl _) rfl).symm
  let seq : ℕ → X := fun k ↦ if k = 0 then a else b
  have h0 := congrFun (congrArg (fun k : (ℕ → X) ≃ₜ (ℕ → X) ↦ k seq) heq) 0
  change seq (Equiv.swap 0 1 0) = seq 0 at h0
  simp [seq] at h0
  exact hab h0.symm

/-! ### 4. Closed extension (`ClosedExtension X`) -/

section ClosedExtension

/-- Every autohomeomorphism of `ClosedExtension X` fixes `ClosedExtension.point`. -/
theorem closedExtension_fixes_point (h : ClosedExtension X ≃ₜ ClosedExtension X) :
    h ClosedExtension.point = ClosedExtension.point := by
  have hpo : IsOpen ({ClosedExtension.point} : Set (ClosedExtension X)) :=
    ClosedExtension.isOpen_iff.2 ⟨by
      have : ClosedExtension.some ⁻¹' ({ClosedExtension.point} : Set (ClosedExtension X)) = ∅ := by
        ext x; simp
      rw [this]; exact isOpen_empty, fun _ ↦ rfl⟩
  have himg : IsOpen ({h ClosedExtension.point} : Set (ClosedExtension X)) := by
    rw [← image_singleton]
    exact h.isOpenMap _ hpo
  have hmem : ClosedExtension.point ∈ ({h ClosedExtension.point} : Set (ClosedExtension X)) :=
    (ClosedExtension.isOpen_iff.1 himg).2 ⟨_, rfl⟩
  exact (mem_singleton_iff.1 hmem).symm

/-- Lift an autohomeomorphism of `X` to `ClosedExtension X` fixing `point`. -/
def closedExtensionLift (f : X ≃ₜ X) : ClosedExtension X ≃ₜ ClosedExtension X where
  toEquiv :=
    { toFun := fun z ↦ match z with
        | ClosedExtension.point => ClosedExtension.point
        | ClosedExtension.some x => ClosedExtension.some (f x)
      invFun := fun z ↦ match z with
        | ClosedExtension.point => ClosedExtension.point
        | ClosedExtension.some x => ClosedExtension.some (f.symm x)
      left_inv := fun z ↦ by
        cases z with
        | point => rfl
        | coe x => exact congrArg ClosedExtension.some (f.symm_apply_apply x)
      right_inv := fun z ↦ by
        cases z with
        | point => rfl
        | coe x => exact congrArg ClosedExtension.some (f.apply_symm_apply x) }
  continuous_toFun := by
    rw [continuous_def]
    intro s hs
    rw [ClosedExtension.isOpen_iff] at hs ⊢
    refine ⟨?_, fun ⟨z, hz⟩ ↦ hs.2 ⟨_, hz⟩⟩
    have heq : ClosedExtension.some ⁻¹' ((fun z ↦ match z with
          | ClosedExtension.point => ClosedExtension.point
          | ClosedExtension.some x => ClosedExtension.some (f x)) ⁻¹' s) =
        f ⁻¹' (ClosedExtension.some ⁻¹' s) := by ext x; rfl
    change IsOpen (ClosedExtension.some ⁻¹' ((fun z ↦ match z with
          | ClosedExtension.point => ClosedExtension.point
          | ClosedExtension.some x => ClosedExtension.some (f x)) ⁻¹' s))
    rw [heq]
    exact hs.1.preimage f.continuous
  continuous_invFun := by
    rw [continuous_def]
    intro s hs
    rw [ClosedExtension.isOpen_iff] at hs ⊢
    refine ⟨?_, fun ⟨z, hz⟩ ↦ hs.2 ⟨_, hz⟩⟩
    have heq : ClosedExtension.some ⁻¹' ((fun z ↦ match z with
          | ClosedExtension.point => ClosedExtension.point
          | ClosedExtension.some x => ClosedExtension.some (f.symm x)) ⁻¹' s) =
        f.symm ⁻¹' (ClosedExtension.some ⁻¹' s) := by ext x; rfl
    change IsOpen (ClosedExtension.some ⁻¹' ((fun z ↦ match z with
          | ClosedExtension.point => ClosedExtension.point
          | ClosedExtension.some x => ClosedExtension.some (f.symm x)) ⁻¹' s))
    rw [heq]
    exact hs.1.preimage f.symm.continuous

/-- `Homeo(ClosedExtension X)` is equivalent to `Homeo(X)`. -/
noncomputable def closedExtensionHomeoEquiv :
    (ClosedExtension X ≃ₜ ClosedExtension X) ≃ (X ≃ₜ X) := by
  have hsome : ∀ (h : ClosedExtension X ≃ₜ ClosedExtension X) (x : X),
      ∃ y : X, h (ClosedExtension.some x) = ClosedExtension.some y := fun h x ↦ by
    cases hz : h (ClosedExtension.some x) with
    | point =>
      exfalso
      have := h.injective (hz.trans (closedExtension_fixes_point h).symm)
      exact ClosedExtension.some_ne_point x this
    | coe y => exact ⟨y, rfl⟩
  let restrict (h : ClosedExtension X ≃ₜ ClosedExtension X) : X ≃ₜ X :=
    { toEquiv :=
        { toFun := fun x ↦ (hsome h x).choose
          invFun := fun y ↦ (hsome h.symm y).choose
          left_inv := fun x ↦ ClosedExtension.some_injective (by
            rw [← (hsome h.symm _).choose_spec, ← (hsome h x).choose_spec, h.symm_apply_apply])
          right_inv := fun y ↦ ClosedExtension.some_injective (by
            rw [← (hsome h _).choose_spec, ← (hsome h.symm y).choose_spec, h.apply_symm_apply]) }
      continuous_toFun := by
        rw [continuous_def]
        intro u hu
        have hu' : IsOpen (insert ClosedExtension.point (ClosedExtension.some '' u)) :=
          ClosedExtension.isOpen_iff.2 ⟨by simp [hu], fun _ ↦ mem_insert _ _⟩
        have hpre := (ClosedExtension.isOpen_iff.1 (hu'.preimage h.continuous)).1
        convert hpre using 1
        ext x
        simp only [mem_preimage, mem_insert_iff, mem_image]
        change (hsome h x).choose ∈ u ↔ h (ClosedExtension.some x) = ClosedExtension.point ∨
          ∃ a ∈ u, ClosedExtension.some a = h (ClosedExtension.some x)
        have hspec := (hsome h x).choose_spec
        constructor
        · intro hm; exact Or.inr ⟨_, hm, hspec.symm⟩
        · rintro (hp | ⟨a, hau, hae⟩)
          · exact absurd (hspec.symm.trans hp) (ClosedExtension.some_ne_point _)
          · exact ClosedExtension.some_injective (hae.trans hspec) ▸ hau
      continuous_invFun := by
        rw [continuous_def]
        intro u hu
        have hu' : IsOpen (insert ClosedExtension.point (ClosedExtension.some '' u)) :=
          ClosedExtension.isOpen_iff.2 ⟨by simp [hu], fun _ ↦ mem_insert _ _⟩
        have hpre := (ClosedExtension.isOpen_iff.1 (hu'.preimage h.symm.continuous)).1
        convert hpre using 1
        ext y
        simp only [mem_preimage, mem_insert_iff, mem_image]
        change (hsome h.symm y).choose ∈ u ↔
          h.symm (ClosedExtension.some y) = ClosedExtension.point ∨
          ∃ a ∈ u, ClosedExtension.some a = h.symm (ClosedExtension.some y)
        have hspec := (hsome h.symm y).choose_spec
        constructor
        · intro hm; exact Or.inr ⟨_, hm, hspec.symm⟩
        · rintro (hp | ⟨a, hau, hae⟩)
          · exact absurd (hspec.symm.trans hp) (ClosedExtension.some_ne_point _)
          · exact ClosedExtension.some_injective (hae.trans hspec) ▸ hau }
  exact
    { toFun := restrict
      invFun := closedExtensionLift
      left_inv := fun h ↦ by
        ext z
        cases z with
        | point => exact (closedExtension_fixes_point h).symm
        | coe x => exact ((hsome h x).choose_spec).symm
      right_inv := fun f ↦ by
        ext x
        exact ClosedExtension.some_injective ((hsome (closedExtensionLift f) x).choose_spec).symm }

theorem closedExtensionLift_trans (f g : X ≃ₜ X) :
    closedExtensionLift (f.trans g) = (closedExtensionLift f).trans (closedExtensionLift g) := by
  ext z
  cases z with
  | point => rfl
  | coe x => rfl

/-- Every closed extension has the homeomorphism fixed-point property (fixing `point`). -/
theorem closedExtension_hfpp : HomeomorphismFixedPointProperty (ClosedExtension X) :=
  ⟨fun h ↦ ⟨ClosedExtension.point, closedExtension_fixes_point h⟩⟩

/-- For nonempty `X`, `ClosedExtension X` is not homogeneous. -/
theorem closedExtension_not_homogeneous [Nonempty X] : ¬HomogeneousSpace (ClosedExtension X) := by
  intro _
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨h, hh⟩ := HomogeneousSpace.out ClosedExtension.point (ClosedExtension.some x)
  rw [closedExtension_fixes_point h] at hh
  exact ClosedExtension.point_ne_some x hh

/-- For nonempty `X`, `ClosedExtension X` does not have open orbits. -/
theorem closedExtension_not_openOrbits [Nonempty X] : ¬OpenOrbitsSpace (ClosedExtension X) :=
  fun _ ↦ closedExtension_not_homogeneous (X := X) openOrbits_connected_homogeneous

/-- `ClosedExtension X` is rigid iff `X` is rigid. -/
theorem closedExtension_rigid_iff : RigidSpace (ClosedExtension X) ↔ RigidSpace X := by
  constructor
  · intro _
    refine ⟨fun f ↦ ?_⟩
    have h := RigidSpace.out (closedExtensionLift f)
    ext x
    exact ClosedExtension.some_injective (congrArg (fun k ↦ k (ClosedExtension.some x)) h)
  · intro _
    refine ⟨fun h ↦ ?_⟩
    have hf : closedExtensionHomeoEquiv h = Homeomorph.refl X := RigidSpace.out _
    have h1 := congrArg closedExtensionHomeoEquiv.symm hf
    rw [Equiv.symm_apply_apply] at h1
    rw [h1]
    ext z
    cases z with
    | point => rfl
    | coe x => rfl

/-- `ClosedExtension X` has a finite homeomorphism group iff `X` does. -/
theorem closedExtension_finiteHomeo_iff :
    FiniteHomeomorphismGroup (ClosedExtension X) ↔ FiniteHomeomorphismGroup X := by
  constructor
  · intro h; have := h.out
    exact ⟨Finite.of_equiv _ closedExtensionHomeoEquiv⟩
  · intro h; have := h.out
    exact ⟨Finite.of_equiv _ closedExtensionHomeoEquiv.symm⟩

/-- `ClosedExtension X` has a countable homeomorphism group iff `X` does. -/
theorem closedExtension_countableHomeo_iff :
    CountableHomeomorphismGroup (ClosedExtension X) ↔ CountableHomeomorphismGroup X := by
  constructor
  · intro h; have := h.out
    exact ⟨Countable.of_equiv _ closedExtensionHomeoEquiv⟩
  · intro h; have := h.out
    exact ⟨Countable.of_equiv _ closedExtensionHomeoEquiv.symm⟩

/-- `ClosedExtension X` has an abelian homeomorphism group iff `X` does. -/
theorem closedExtension_abelian_iff :
    AbelianHomeomorphismGroup (ClosedExtension X) ↔ AbelianHomeomorphismGroup X := by
  constructor
  · intro _
    refine ⟨fun f g ↦ ?_⟩
    have h := AbelianHomeomorphismGroup.out (closedExtensionLift f) (closedExtensionLift g)
    rw [← closedExtensionLift_trans, ← closedExtensionLift_trans] at h
    exact closedExtensionHomeoEquiv.symm.injective h
  · intro _
    refine ⟨fun h₁ h₂ ↦ ?_⟩
    rw [← closedExtensionHomeoEquiv.symm_apply_apply h₁,
      ← closedExtensionHomeoEquiv.symm_apply_apply h₂]
    change (closedExtensionLift _).trans (closedExtensionLift _) =
      (closedExtensionLift _).trans (closedExtensionLift _)
    rw [← closedExtensionLift_trans, ← closedExtensionLift_trans,
      AbelianHomeomorphismGroup.out]

/-- `ClosedExtension X` has a torsion homeomorphism group iff `X` does. -/
theorem closedExtension_torsion_iff :
    TorsionHomeomorphismGroup (ClosedExtension X) ↔ TorsionHomeomorphismGroup X := by
  have hiter : ∀ (f : X ≃ₜ X) (n : ℕ) (x : X),
      (closedExtensionLift f : ClosedExtension X → ClosedExtension X)^[n] (ClosedExtension.some x) =
        ClosedExtension.some ((f : X → X)^[n] x) := fun f n ↦ by
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x]
      rfl
  constructor
  · intro _
    refine ⟨fun f ↦ ?_⟩
    obtain ⟨n, hn, hfn⟩ := TorsionHomeomorphismGroup.out (closedExtensionLift f)
    refine ⟨n, hn, funext fun x ↦ ?_⟩
    have := congrFun hfn (ClosedExtension.some x)
    rw [hiter] at this
    exact ClosedExtension.some_injective this
  · intro _
    refine ⟨fun h ↦ ?_⟩
    obtain ⟨n, hn, hfn⟩ := TorsionHomeomorphismGroup.out (closedExtensionHomeoEquiv h)
    refine ⟨n, hn, funext fun z ↦ ?_⟩
    have heq : h = closedExtensionLift (closedExtensionHomeoEquiv h) :=
      (closedExtensionHomeoEquiv.symm_apply_apply h).symm
    rw [heq]
    cases z with
    | point => exact Function.iterate_fixed rfl n
    | coe x =>
      rw [hiter, congrFun hfn x]
      rfl

/-- `ClosedExtension X` has finitely many orbits iff `X` does. -/
theorem closedExtension_finitelyManyOrbits_iff :
    FinitelyManyOrbitsSpace (ClosedExtension X) ↔ FinitelyManyOrbitsSpace X := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set, finitelyManyOrbitsSpace_iff_exists_finite_set]
  constructor
  · rintro ⟨S, hSf, hScov⟩
    refine ⟨ClosedExtension.some ⁻¹' S, hSf.preimage ClosedExtension.some_injective.injOn,
      fun x ↦ ?_⟩
    obtain ⟨s, hsS, h, hhs⟩ := hScov (ClosedExtension.some x)
    cases s with
    | point =>
      exfalso
      rw [closedExtension_fixes_point h] at hhs
      exact ClosedExtension.point_ne_some x hhs
    | coe a =>
      refine ⟨a, hsS, closedExtensionHomeoEquiv h, ClosedExtension.some_injective ?_⟩
      have heq : h = closedExtensionLift (closedExtensionHomeoEquiv h) :=
        (closedExtensionHomeoEquiv.symm_apply_apply h).symm
      rw [heq] at hhs
      exact hhs
  · rintro ⟨S, hSf, hScov⟩
    refine ⟨insert ClosedExtension.point (ClosedExtension.some '' S),
      (hSf.image _).insert _, fun z ↦ ?_⟩
    cases z with
    | point => exact ⟨ClosedExtension.point, mem_insert _ _, Homeomorph.refl _, rfl⟩
    | coe x =>
      obtain ⟨a, haS, f, hfa⟩ := hScov x
      exact ⟨ClosedExtension.some a, mem_insert_of_mem _ ⟨a, haS, rfl⟩,
        closedExtensionLift f, congrArg ClosedExtension.some hfa⟩

/-- For any discrete space `X`, `ClosedExtension X` has a compact-open topological homeomorphism
group (its compact-open topology equals the pointwise convergence topology on `Homeo(X)`). -/
theorem closedExtension_compactOpenHomeoGroup_of_discrete [DiscreteTopology X] :
    CompactOpenHomeoGroup (ClosedExtension X) := by
  let : TopologicalSpace (ClosedExtension X ≃ₜ ClosedExtension X) :=
    compactOpenHomeoTopology (ClosedExtension X)
  have hsub : ∀ x y : X,
      IsOpen {h : ClosedExtension X ≃ₜ ClosedExtension X |
        h (ClosedExtension.some x) = ClosedExtension.some y} := fun x y ↦ by
    have hUo : IsOpen ({ClosedExtension.point, ClosedExtension.some y} : Set (ClosedExtension X)) :=
      ClosedExtension.isOpen_iff.2 ⟨isOpen_discrete _, fun _ ↦ mem_insert _ _⟩
    have heq : {h : ClosedExtension X ≃ₜ ClosedExtension X |
          h (ClosedExtension.some x) = ClosedExtension.some y} =
        Homeomorph.asContinuousMap ⁻¹' {f : C(ClosedExtension X, ClosedExtension X) |
          MapsTo f {ClosedExtension.some x} {ClosedExtension.point, ClosedExtension.some y}} := by
      ext h
      simp only [mem_preimage, mem_ofPred_eq, MapsTo, mem_singleton_iff,
        Homeomorph.coe_asContinuousMap, forall_eq, mem_insert_iff]
      constructor
      · intro heq; exact Or.inr heq
      · rintro (hp | hy)
        · exfalso
          exact ClosedExtension.some_ne_point x
            (h.injective (hp.trans (closedExtension_fixes_point h).symm))
        · exact hy
    rw [heq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton hUo).preimage
      continuous_induced_dom
  have hKfin : ∀ K : Set (ClosedExtension X), IsCompact K → K.Finite := fun K hKc ↦ by
    have hcl : IsClosed (ClosedExtension.some '' (ClosedExtension.some ⁻¹' K) :
        Set (ClosedExtension X)) := by
      rw [← isOpen_compl_iff, ClosedExtension.isOpen_iff]
      refine ⟨isOpen_discrete _, fun _ hmem ↦ ?_⟩
      obtain ⟨x, _, hx⟩ := hmem
      exact ClosedExtension.some_ne_point x hx
    have hsub_K : ClosedExtension.some '' (ClosedExtension.some ⁻¹' K) ⊆ K :=
      image_preimage_subset _ _
    have hKc' : IsCompact (ClosedExtension.some '' (ClosedExtension.some ⁻¹' K)) :=
      hKc.of_isClosed_subset hcl hsub_K
    have hXfin : (ClosedExtension.some ⁻¹' K).Finite := by
      have hc : IsCompact (ClosedExtension.some ⁻¹' K) := by
        rw [ClosedExtension.isClosedEmbedding_some.isCompact_iff]
        exact hKc'
      exact hc.finite_of_discrete
    refine ((hXfin.image ClosedExtension.some).insert ClosedExtension.point).subset fun z hz ↦ ?_
    cases z with
    | point => exact mem_insert _ _
    | coe x => exact mem_insert_of_mem _ ⟨x, hz, rfl⟩
  have hcont_iff : ∀ {Y : Type u} [TopologicalSpace Y]
      (φ : Y → (ClosedExtension X ≃ₜ ClosedExtension X)),
      Continuous φ ↔
        ∀ x y : X, IsOpen {p : Y | φ p (ClosedExtension.some x) = ClosedExtension.some y} :=
    fun {Y} _ φ ↦ by
      constructor
      · intro hφ x y; exact (hsub x y).preimage hφ
      · intro hopen
        rw [continuous_induced_rng]
        change Continuous (fun p : Y ↦ (φ p).asContinuousMap)
        rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
        rintro _ ⟨K, hKc, U, hUo, rfl⟩
        have hKf : K.Finite := hKfin K hKc
        have heq : (fun p : Y ↦ (φ p).asContinuousMap) ⁻¹' {f | MapsTo f K U} =
            ⋂ z ∈ K, {p : Y | φ p z ∈ U} := by
          ext p; simp [MapsTo]
        rw [heq]
        refine hKf.isOpen_biInter fun z _ ↦ ?_
        cases z with
        | point =>
          by_cases hp : ClosedExtension.point ∈ U
          · convert isOpen_univ using 1
            ext p; simp [closedExtension_fixes_point, hp]
          · convert isOpen_empty using 1
            ext p; simp [closedExtension_fixes_point, hp]
        | coe x =>
          have heq2 : {p : Y | φ p (ClosedExtension.some x) ∈ U} =
              ⋃ y ∈ ClosedExtension.some ⁻¹' U,
                {p : Y | φ p (ClosedExtension.some x) = ClosedExtension.some y} := by
            ext p
            simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
            constructor
            · intro hmem
              cases hz : φ p (ClosedExtension.some x) with
              | point =>
                exfalso
                exact ClosedExtension.some_ne_point x
                  ((φ p).injective (hz.trans (closedExtension_fixes_point (φ p)).symm))
              | coe y => exact ⟨y, hz ▸ hmem, rfl⟩
            · rintro ⟨y, hyU, heq⟩; rwa [heq]
          rw [heq2]
          exact isOpen_biUnion fun y _ ↦ hopen x y
  refine ⟨?_, ?_⟩
  · rw [hcont_iff]
    intro x z
    have heq : {p : (ClosedExtension X ≃ₜ ClosedExtension X) ×
          (ClosedExtension X ≃ₜ ClosedExtension X) |
          (p.1.trans p.2) (ClosedExtension.some x) = ClosedExtension.some z} =
        ⋃ y : X, ({f | f (ClosedExtension.some x) = ClosedExtension.some y} ×ˢ
          {g | g (ClosedExtension.some y) = ClosedExtension.some z}) := by
      ext ⟨f, g⟩
      simp only [mem_ofPred_eq, Homeomorph.trans_apply, mem_iUnion, mem_prod]
      constructor
      · intro hgf
        cases hf : f (ClosedExtension.some x) with
        | point =>
          exfalso
          exact ClosedExtension.some_ne_point x
            (f.injective (hf.trans (closedExtension_fixes_point f).symm))
        | coe y => exact ⟨y, rfl, hf ▸ hgf⟩
      · rintro ⟨y, hfy, hgz⟩; rw [hfy, hgz]
    rw [heq]
    exact isOpen_iUnion fun y ↦ (hsub x y).prod (hsub y z)
  · rw [hcont_iff]
    intro x y
    have heq : {h : ClosedExtension X ≃ₜ ClosedExtension X |
          h.symm (ClosedExtension.some x) = ClosedExtension.some y} =
        {h | h (ClosedExtension.some y) = ClosedExtension.some x} := by
      ext h
      change h.symm (ClosedExtension.some x) = ClosedExtension.some y ↔
        h (ClosedExtension.some y) = ClosedExtension.some x
      rw [Homeomorph.symm_apply_eq, eq_comm]
    rw [heq]
    exact hsub y x

end ClosedExtension

/-! ### 5. Open extension (`OpenExtension X`) -/

section OpenExtension

/-- Every autohomeomorphism of `OpenExtension X` fixes `OpenExtension.point`. -/
theorem openExtension_fixes_point (h : OpenExtension X ≃ₜ OpenExtension X) :
    h OpenExtension.point = OpenExtension.point := by
  have hpc : IsClosed ({OpenExtension.point} : Set (OpenExtension X)) := by
    rw [← isOpen_compl_iff, OpenExtension.isOpen_iff]
    exact ⟨by
      have : OpenExtension.some ⁻¹' ({OpenExtension.point} : Set (OpenExtension X))ᶜ = univ := by
        ext x; simp
      rw [this]; exact isOpen_univ, fun hp ↦ absurd rfl hp⟩
  have himg : IsClosed ({h OpenExtension.point} : Set (OpenExtension X)) := by
    rw [← image_singleton]
    exact (h.isClosed_image (s := {OpenExtension.point})).2 hpc
  by_contra hne
  have hopen : IsOpen ({h OpenExtension.point}ᶜ : Set (OpenExtension X)) := himg.isOpen_compl
  have hmem : OpenExtension.point ∈ ({h OpenExtension.point}ᶜ : Set (OpenExtension X)) :=
    fun heq ↦ hne (mem_singleton_iff.1 heq).symm
  have huniv : ({h OpenExtension.point}ᶜ : Set (OpenExtension X)) = univ :=
    (OpenExtension.isOpen_iff.1 hopen).2 hmem
  have : h OpenExtension.point ∈ ({h OpenExtension.point}ᶜ : Set (OpenExtension X)) :=
    huniv ▸ mem_univ _
  exact this rfl

/-- Lift an autohomeomorphism of `X` to `OpenExtension X` fixing `point`. -/
def openExtensionLift (f : X ≃ₜ X) : OpenExtension X ≃ₜ OpenExtension X where
  toEquiv :=
    { toFun := fun z ↦ match z with
        | OpenExtension.point => OpenExtension.point
        | OpenExtension.some x => OpenExtension.some (f x)
      invFun := fun z ↦ match z with
        | OpenExtension.point => OpenExtension.point
        | OpenExtension.some x => OpenExtension.some (f.symm x)
      left_inv := fun z ↦ by
        cases z with
        | point => rfl
        | coe x => exact congrArg OpenExtension.some (f.symm_apply_apply x)
      right_inv := fun z ↦ by
        cases z with
        | point => rfl
        | coe x => exact congrArg OpenExtension.some (f.apply_symm_apply x) }
  continuous_toFun := by
    rw [continuous_def]
    intro s hs
    rw [OpenExtension.isOpen_iff] at hs ⊢
    refine ⟨?_, fun hp ↦ by rw [hs.2 hp]; exact preimage_univ⟩
    have heq : OpenExtension.some ⁻¹' ((fun z ↦ match z with
          | OpenExtension.point => OpenExtension.point
          | OpenExtension.some x => OpenExtension.some (f x)) ⁻¹' s) =
        f ⁻¹' (OpenExtension.some ⁻¹' s) := by ext x; rfl
    change IsOpen (OpenExtension.some ⁻¹' ((fun z ↦ match z with
          | OpenExtension.point => OpenExtension.point
          | OpenExtension.some x => OpenExtension.some (f x)) ⁻¹' s))
    rw [heq]
    exact hs.1.preimage f.continuous
  continuous_invFun := by
    rw [continuous_def]
    intro s hs
    rw [OpenExtension.isOpen_iff] at hs ⊢
    refine ⟨?_, fun hp ↦ by rw [hs.2 hp]; exact preimage_univ⟩
    have heq : OpenExtension.some ⁻¹' ((fun z ↦ match z with
          | OpenExtension.point => OpenExtension.point
          | OpenExtension.some x => OpenExtension.some (f.symm x)) ⁻¹' s) =
        f.symm ⁻¹' (OpenExtension.some ⁻¹' s) := by ext x; rfl
    change IsOpen (OpenExtension.some ⁻¹' ((fun z ↦ match z with
          | OpenExtension.point => OpenExtension.point
          | OpenExtension.some x => OpenExtension.some (f.symm x)) ⁻¹' s))
    rw [heq]
    exact hs.1.preimage f.symm.continuous

/-- `Homeo(OpenExtension X)` is equivalent to `Homeo(X)`. -/
noncomputable def openExtensionHomeoEquiv :
    (OpenExtension X ≃ₜ OpenExtension X) ≃ (X ≃ₜ X) := by
  have hsome : ∀ (h : OpenExtension X ≃ₜ OpenExtension X) (x : X),
      ∃ y : X, h (OpenExtension.some x) = OpenExtension.some y := fun h x ↦ by
    cases hz : h (OpenExtension.some x) with
    | point =>
      exfalso
      have := h.injective (hz.trans (openExtension_fixes_point h).symm)
      exact OpenExtension.some_ne_point x this
    | coe y => exact ⟨y, rfl⟩
  let restrict (h : OpenExtension X ≃ₜ OpenExtension X) : X ≃ₜ X :=
    { toEquiv :=
        { toFun := fun x ↦ (hsome h x).choose
          invFun := fun y ↦ (hsome h.symm y).choose
          left_inv := fun x ↦ OpenExtension.some_injective (by
            rw [← (hsome h.symm _).choose_spec, ← (hsome h x).choose_spec, h.symm_apply_apply])
          right_inv := fun y ↦ OpenExtension.some_injective (by
            rw [← (hsome h _).choose_spec, ← (hsome h.symm y).choose_spec, h.apply_symm_apply]) }
      continuous_toFun := by
        rw [continuous_def]
        intro u hu
        have hu' : IsOpen (OpenExtension.some '' u : Set (OpenExtension X)) :=
          OpenExtension.isOpen_iff.2 ⟨by simp [hu], fun ⟨x, _, hx⟩ ↦
            absurd hx (OpenExtension.some_ne_point x)⟩
        have hpre := (OpenExtension.isOpen_iff.1 (hu'.preimage h.continuous)).1
        convert hpre using 1
        ext x
        simp only [mem_preimage, mem_image]
        change (hsome h x).choose ∈ u ↔
          ∃ a ∈ u, OpenExtension.some a = h (OpenExtension.some x)
        have hspec := (hsome h x).choose_spec
        constructor
        · intro hm; exact ⟨_, hm, hspec.symm⟩
        · rintro ⟨a, hau, hae⟩
          exact OpenExtension.some_injective (hae.trans hspec) ▸ hau
      continuous_invFun := by
        rw [continuous_def]
        intro u hu
        have hu' : IsOpen (OpenExtension.some '' u : Set (OpenExtension X)) :=
          OpenExtension.isOpen_iff.2 ⟨by simp [hu], fun ⟨x, _, hx⟩ ↦
            absurd hx (OpenExtension.some_ne_point x)⟩
        have hpre := (OpenExtension.isOpen_iff.1 (hu'.preimage h.symm.continuous)).1
        convert hpre using 1
        ext y
        simp only [mem_preimage, mem_image]
        change (hsome h.symm y).choose ∈ u ↔
          ∃ a ∈ u, OpenExtension.some a = h.symm (OpenExtension.some y)
        have hspec := (hsome h.symm y).choose_spec
        constructor
        · intro hm; exact ⟨_, hm, hspec.symm⟩
        · rintro ⟨a, hau, hae⟩
          exact OpenExtension.some_injective (hae.trans hspec) ▸ hau }
  exact
    { toFun := restrict
      invFun := openExtensionLift
      left_inv := fun h ↦ by
        ext z
        cases z with
        | point => exact (openExtension_fixes_point h).symm
        | coe x => exact ((hsome h x).choose_spec).symm
      right_inv := fun f ↦ by
        ext x
        exact OpenExtension.some_injective ((hsome (openExtensionLift f) x).choose_spec).symm }

theorem openExtensionLift_trans (f g : X ≃ₜ X) :
    openExtensionLift (f.trans g) = (openExtensionLift f).trans (openExtensionLift g) := by
  ext z
  cases z with
  | point => rfl
  | coe x => rfl

/-- Every open extension has the homeomorphism fixed-point property (fixing `point`). -/
theorem openExtension_hfpp : HomeomorphismFixedPointProperty (OpenExtension X) :=
  ⟨fun h ↦ ⟨OpenExtension.point, openExtension_fixes_point h⟩⟩

/-- For nonempty `X`, `OpenExtension X` is not homogeneous. -/
theorem openExtension_not_homogeneous [Nonempty X] : ¬HomogeneousSpace (OpenExtension X) := by
  intro _
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨h, hh⟩ := HomogeneousSpace.out OpenExtension.point (OpenExtension.some x)
  rw [openExtension_fixes_point h] at hh
  exact OpenExtension.point_ne_some x hh

/-- For nonempty `X`, `OpenExtension X` does not have open orbits. -/
theorem openExtension_not_openOrbits [Nonempty X] : ¬OpenOrbitsSpace (OpenExtension X) := by
  intro _
  obtain ⟨x⟩ := ‹Nonempty X›
  have hpo : IsOpen {y : OpenExtension X |
      ∃ h : OpenExtension X ≃ₜ OpenExtension X, h OpenExtension.point = y} :=
    OpenOrbitsSpace.out OpenExtension.point
  have huniv : {y : OpenExtension X |
      ∃ h : OpenExtension X ≃ₜ OpenExtension X, h OpenExtension.point = y} = univ :=
    (OpenExtension.isOpen_iff.1 hpo).2 ⟨Homeomorph.refl _, rfl⟩
  have hmem : OpenExtension.some x ∈ {y : OpenExtension X |
      ∃ h : OpenExtension X ≃ₜ OpenExtension X, h OpenExtension.point = y} :=
    huniv ▸ mem_univ _
  obtain ⟨h, hh⟩ := hmem
  rw [openExtension_fixes_point h] at hh
  exact OpenExtension.point_ne_some x hh

/-- `OpenExtension X` is rigid iff `X` is rigid. -/
theorem openExtension_rigid_iff : RigidSpace (OpenExtension X) ↔ RigidSpace X := by
  constructor
  · intro _
    refine ⟨fun f ↦ ?_⟩
    have h := RigidSpace.out (openExtensionLift f)
    ext x
    exact OpenExtension.some_injective (congrArg (fun k ↦ k (OpenExtension.some x)) h)
  · intro _
    refine ⟨fun h ↦ ?_⟩
    have hf : openExtensionHomeoEquiv h = Homeomorph.refl X := RigidSpace.out _
    have h1 := congrArg openExtensionHomeoEquiv.symm hf
    rw [Equiv.symm_apply_apply] at h1
    rw [h1]
    ext z
    cases z with
    | point => rfl
    | coe x => rfl

/-- `OpenExtension X` has a finite homeomorphism group iff `X` does. -/
theorem openExtension_finiteHomeo_iff :
    FiniteHomeomorphismGroup (OpenExtension X) ↔ FiniteHomeomorphismGroup X := by
  constructor
  · intro h; have := h.out
    exact ⟨Finite.of_equiv _ openExtensionHomeoEquiv⟩
  · intro h; have := h.out
    exact ⟨Finite.of_equiv _ openExtensionHomeoEquiv.symm⟩

/-- `OpenExtension X` has a countable homeomorphism group iff `X` does. -/
theorem openExtension_countableHomeo_iff :
    CountableHomeomorphismGroup (OpenExtension X) ↔ CountableHomeomorphismGroup X := by
  constructor
  · intro h; have := h.out
    exact ⟨Countable.of_equiv _ openExtensionHomeoEquiv⟩
  · intro h; have := h.out
    exact ⟨Countable.of_equiv _ openExtensionHomeoEquiv.symm⟩

/-- `OpenExtension X` has an abelian homeomorphism group iff `X` does. -/
theorem openExtension_abelian_iff :
    AbelianHomeomorphismGroup (OpenExtension X) ↔ AbelianHomeomorphismGroup X := by
  constructor
  · intro _
    refine ⟨fun f g ↦ ?_⟩
    have h := AbelianHomeomorphismGroup.out (openExtensionLift f) (openExtensionLift g)
    rw [← openExtensionLift_trans, ← openExtensionLift_trans] at h
    exact openExtensionHomeoEquiv.symm.injective h
  · intro _
    refine ⟨fun h₁ h₂ ↦ ?_⟩
    rw [← openExtensionHomeoEquiv.symm_apply_apply h₁,
      ← openExtensionHomeoEquiv.symm_apply_apply h₂]
    change (openExtensionLift _).trans (openExtensionLift _) =
      (openExtensionLift _).trans (openExtensionLift _)
    rw [← openExtensionLift_trans, ← openExtensionLift_trans,
      AbelianHomeomorphismGroup.out]

/-- `OpenExtension X` has a torsion homeomorphism group iff `X` does. -/
theorem openExtension_torsion_iff :
    TorsionHomeomorphismGroup (OpenExtension X) ↔ TorsionHomeomorphismGroup X := by
  have hiter : ∀ (f : X ≃ₜ X) (n : ℕ) (x : X),
      (openExtensionLift f : OpenExtension X → OpenExtension X)^[n] (OpenExtension.some x) =
        OpenExtension.some ((f : X → X)^[n] x) := fun f n ↦ by
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x]
      rfl
  constructor
  · intro _
    refine ⟨fun f ↦ ?_⟩
    obtain ⟨n, hn, hfn⟩ := TorsionHomeomorphismGroup.out (openExtensionLift f)
    refine ⟨n, hn, funext fun x ↦ ?_⟩
    have := congrFun hfn (OpenExtension.some x)
    rw [hiter] at this
    exact OpenExtension.some_injective this
  · intro _
    refine ⟨fun h ↦ ?_⟩
    obtain ⟨n, hn, hfn⟩ := TorsionHomeomorphismGroup.out (openExtensionHomeoEquiv h)
    refine ⟨n, hn, funext fun z ↦ ?_⟩
    have heq : h = openExtensionLift (openExtensionHomeoEquiv h) :=
      (openExtensionHomeoEquiv.symm_apply_apply h).symm
    rw [heq]
    cases z with
    | point => exact Function.iterate_fixed rfl n
    | coe x =>
      rw [hiter, congrFun hfn x]
      rfl

/-- `OpenExtension X` has finitely many orbits iff `X` does. -/
theorem openExtension_finitelyManyOrbits_iff :
    FinitelyManyOrbitsSpace (OpenExtension X) ↔ FinitelyManyOrbitsSpace X := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set, finitelyManyOrbitsSpace_iff_exists_finite_set]
  constructor
  · rintro ⟨S, hSf, hScov⟩
    refine ⟨OpenExtension.some ⁻¹' S, hSf.preimage OpenExtension.some_injective.injOn,
      fun x ↦ ?_⟩
    obtain ⟨s, hsS, h, hhs⟩ := hScov (OpenExtension.some x)
    cases s with
    | point =>
      exfalso
      rw [openExtension_fixes_point h] at hhs
      exact OpenExtension.point_ne_some x hhs
    | coe a =>
      refine ⟨a, hsS, openExtensionHomeoEquiv h, OpenExtension.some_injective ?_⟩
      have heq : h = openExtensionLift (openExtensionHomeoEquiv h) :=
        (openExtensionHomeoEquiv.symm_apply_apply h).symm
      rw [heq] at hhs
      exact hhs
  · rintro ⟨S, hSf, hScov⟩
    refine ⟨insert OpenExtension.point (OpenExtension.some '' S),
      (hSf.image _).insert _, fun z ↦ ?_⟩
    cases z with
    | point => exact ⟨OpenExtension.point, mem_insert _ _, Homeomorph.refl _, rfl⟩
    | coe x =>
      obtain ⟨a, haS, f, hfa⟩ := hScov x
      exact ⟨OpenExtension.some a, mem_insert_of_mem _ ⟨a, haS, rfl⟩,
        openExtensionLift f, congrArg OpenExtension.some hfa⟩

/-- For any discrete space `X`, `OpenExtension X` has a compact-open topological homeomorphism
group (its compact-open topology equals the pointwise convergence topology on `Homeo(X)`). -/
theorem openExtension_compactOpenHomeoGroup_of_discrete [DiscreteTopology X] :
    CompactOpenHomeoGroup (OpenExtension X) := by
  let : TopologicalSpace (OpenExtension X ≃ₜ OpenExtension X) :=
    compactOpenHomeoTopology (OpenExtension X)
  have hsub : ∀ x y : X,
      IsOpen {h : OpenExtension X ≃ₜ OpenExtension X |
        h (OpenExtension.some x) = OpenExtension.some y} := fun x y ↦ by
    have hUo : IsOpen ({OpenExtension.some y} : Set (OpenExtension X)) :=
      OpenExtension.isOpen_iff.2 ⟨isOpen_discrete _, fun hp ↦
        absurd (mem_singleton_iff.1 hp) (OpenExtension.point_ne_some y)⟩
    have heq : {h : OpenExtension X ≃ₜ OpenExtension X |
          h (OpenExtension.some x) = OpenExtension.some y} =
        Homeomorph.asContinuousMap ⁻¹' {f : C(OpenExtension X, OpenExtension X) |
          MapsTo f {OpenExtension.some x} {OpenExtension.some y}} := by
      ext h
      simp [MapsTo]
    rw [heq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton hUo).preimage
      continuous_induced_dom
  have hcont_iff : ∀ {Y : Type u} [TopologicalSpace Y]
      (φ : Y → (OpenExtension X ≃ₜ OpenExtension X)),
      Continuous φ ↔
        ∀ x y : X, IsOpen {p : Y | φ p (OpenExtension.some x) = OpenExtension.some y} :=
    fun {Y} _ φ ↦ by
      constructor
      · intro hφ x y; exact (hsub x y).preimage hφ
      · intro hopen
        rw [continuous_induced_rng]
        change Continuous (fun p : Y ↦ (φ p).asContinuousMap)
        rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
        rintro _ ⟨K, hKc, U, hUo, rfl⟩
        by_cases hpU : OpenExtension.point ∈ U
        · have hUuniv : U = univ := (OpenExtension.isOpen_iff.1 hUo).2 hpU
          subst hUuniv
          convert isOpen_univ using 1
          ext p; simp [MapsTo]
        · by_cases hpK : OpenExtension.point ∈ K
          · convert isOpen_empty using 1
            ext p
            simp only [mem_preimage, mem_ofPred_eq, MapsTo, Homeomorph.coe_asContinuousMap,
              mem_empty_iff_false, iff_false]
            intro hm
            have := hm hpK
            rw [openExtension_fixes_point (φ p)] at this
            exact hpU this
          · have hKf : K.Finite := by
              have hc : IsCompact (OpenExtension.some ⁻¹' K) := by
                rw [OpenExtension.isOpenEmbedding_some.isCompact_iff,
                  OpenExtension.image_some_preimage_some hpK]
                exact hKc
              have hXfin := hc.finite_of_discrete
              rw [← OpenExtension.image_some_preimage_some hpK]
              exact hXfin.image OpenExtension.some
            have heq : (fun p : Y ↦ (φ p).asContinuousMap) ⁻¹' {f | MapsTo f K U} =
                ⋂ z ∈ K, {p : Y | φ p z ∈ U} := by
              ext p; simp [MapsTo]
            rw [heq]
            refine hKf.isOpen_biInter fun z hzK ↦ ?_
            cases z with
            | point => exact absurd hzK hpK
            | coe x =>
              have heq2 : {p : Y | φ p (OpenExtension.some x) ∈ U} =
                  ⋃ y ∈ OpenExtension.some ⁻¹' U,
                    {p : Y | φ p (OpenExtension.some x) = OpenExtension.some y} := by
                ext p
                simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
                constructor
                · intro hmem
                  cases hz : φ p (OpenExtension.some x) with
                  | point =>
                    exfalso
                    exact OpenExtension.some_ne_point x
                      ((φ p).injective (hz.trans (openExtension_fixes_point (φ p)).symm))
                  | coe y => exact ⟨y, hz ▸ hmem, rfl⟩
                · rintro ⟨y, hyU, heq⟩; rwa [heq]
              rw [heq2]
              exact isOpen_biUnion fun y _ ↦ hopen x y
  refine ⟨?_, ?_⟩
  · rw [hcont_iff]
    intro x z
    have heq : {p : (OpenExtension X ≃ₜ OpenExtension X) ×
          (OpenExtension X ≃ₜ OpenExtension X) |
          (p.1.trans p.2) (OpenExtension.some x) = OpenExtension.some z} =
        ⋃ y : X, ({f | f (OpenExtension.some x) = OpenExtension.some y} ×ˢ
          {g | g (OpenExtension.some y) = OpenExtension.some z}) := by
      ext ⟨f, g⟩
      simp only [mem_ofPred_eq, Homeomorph.trans_apply, mem_iUnion, mem_prod]
      constructor
      · intro hgf
        cases hf : f (OpenExtension.some x) with
        | point =>
          exfalso
          exact OpenExtension.some_ne_point x
            (f.injective (hf.trans (openExtension_fixes_point f).symm))
        | coe y => exact ⟨y, rfl, hf ▸ hgf⟩
      · rintro ⟨y, hfy, hgz⟩; rw [hfy, hgz]
    rw [heq]
    exact isOpen_iUnion fun y ↦ (hsub x y).prod (hsub y z)
  · rw [hcont_iff]
    intro x y
    have heq : {h : OpenExtension X ≃ₜ OpenExtension X |
          h.symm (OpenExtension.some x) = OpenExtension.some y} =
        {h | h (OpenExtension.some y) = OpenExtension.some x} := by
      ext h
      change h.symm (OpenExtension.some x) = OpenExtension.some y ↔
        h (OpenExtension.some y) = OpenExtension.some x
      rw [Homeomorph.symm_apply_eq, eq_comm]
    rw [heq]
    exact hsub y x

end OpenExtension

end TopologyByExample.HomeoGroups
