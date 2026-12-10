/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.InductiveDimension.Functions
public import LeanPool.TopologyByExample.Operators.CountablePower
public import LeanPool.TopologyByExample.Operators.OnePoint
public import LeanPool.TopologyByExample.Operators.Wedge
public import LeanPool.TopologyByExample.Spaces.Brooms
public import LeanPool.TopologyByExample.Spaces.DispersionDouble
public import LeanPool.TopologyByExample.Spaces.ErdosDimension
public import LeanPool.TopologyByExample.Spaces.IndecomposableExamples
public import LeanPool.TopologyByExample.Spaces.RationalErdosDimension
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.UniversalDendrite
public import LeanPool.TopologyByExample.Theorems.PathToArc
public import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesClassic1
public import LeanPool.TopologyByExample.Theorems.PolishSpacesClassic2
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCompactDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesOperators
public import LeanPool.TopologyByExample.Theorems.PolishSpacesOrderDim

/-!
# Polish-space atlas v3: operator transfers, dimension engines, and classic space evaluations

This file provides:

* **Closed-point wedge sum (`ClosedPointWedge X Y`)**: transfers for punctiformity, countable
  dispersion sets, the fixed-point property, contractibility reflection, nowhere local compactness,
  absence of isolated points, covering dimension (`CoveringDimLe`, `DimAtMostOneSpace`,
  `FiniteDimensionalSpace`), countable dimensionality, weak infinite dimensionality, real-line
  embeddability reflection, non-homogeneity criteria, and self-wedge non-rigidity.
* **One-point compactification (`OnePoint X`)**: covering dimension, dimension at most one, finite
  dimensionality, weak infinite dimensionality, countable dimensionality equivalence, and
  reflections of punctiformity and real-line embeddability.
* **Countable power (`ℕ → X`)**: equivalences for contractibility and punctiformity, reflections
  of covering dimension, countable dimensionality, weak infinite dimensionality, real-line
  embeddability, and countable dispersion sets, plus Hilbert-cube obstructions for Hausdorff spaces
  containing a nonconstant path and non-totally-disconnected obstructions for real-line
  embeddability and countable dispersion sets.
* **General dimension engines**: covering dimension for sequential inverse limits of compact
  Hausdorff spaces, the countable sum theorem for zero-dimensionality in normal Lindelöf spaces,
  and `ind ≤ 1 → dim ≤ 1` for separable metric spaces.
* **Polish space evaluations**: dyadic solenoid, bucket-handle continuum, complete and rational
  Erdős spaces, complete Erdős dispersion space, two-point Erdős dispersion double, extended
  topologist's sine curve, Warsaw circle, infinite broom, and Wazewski's universal dendrite.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function Real unitInterval
open scoped OnePoint

namespace TopologyByExample.PolishSpaces

universe u v

/-! ### Section 1: Closed-point wedge sum (`ClosedPointWedge X Y`) -/

section WedgeTransfers

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A `WedgeAt` of two spaces is punctiform iff both summands are punctiform. -/
theorem wedgeAt_punctiform_iff {x₀ : X} {y₀ : Y} :
    PunctiformSpace (WedgeAt X Y x₀ y₀) ↔ PunctiformSpace X ∧ PunctiformSpace Y := by
  constructor
  · intro _
    refine ⟨⟨fun K hKc hKconn a ha b hb ↦ ?_⟩, ⟨fun K hKc hKconn a ha b hb ↦ ?_⟩⟩
    · have hsub := PunctiformSpace.out (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' K)
        (hKc.image WedgeAt.continuous_inl)
        (hKconn.image _ WedgeAt.continuous_inl.continuousOn)
      exact WedgeAt.inl_injective (hsub ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
    · have hsub := PunctiformSpace.out (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) '' K)
        (hKc.image WedgeAt.continuous_inr)
        (hKconn.image _ WedgeAt.continuous_inr.continuousOn)
      exact WedgeAt.inr_injective (hsub ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  · rintro ⟨_, _⟩
    refine ⟨fun K hKc hKconn z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    have hL := PunctiformSpace.out (WedgeAt.retractLeft '' K)
      (hKc.image WedgeAt.continuous_retractLeft)
      (hKconn.image _ WedgeAt.continuous_retractLeft.continuousOn)
      ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    have hR := PunctiformSpace.out (WedgeAt.retractRight '' K)
      (hKc.image WedgeAt.continuous_retractRight)
      (hKconn.image _ WedgeAt.continuous_retractRight.continuousOn)
      ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    cases z₁ with
    | glue =>
      cases z₂ with
      | glue => rfl
      | left x => exact absurd hL.symm x.property
      | right y => exact absurd hR.symm y.property
    | left x₁ =>
      cases z₂ with
      | glue => exact absurd hL x₁.property
      | left x₂ => exact congrArg WedgeAt.left (Subtype.ext hL)
      | right y₂ => exact absurd hL x₁.property
    | right y₁ =>
      cases z₂ with
      | glue => exact absurd hR y₁.property
      | left x₂ => exact absurd hL.symm x₂.property
      | right y₂ => exact congrArg WedgeAt.right (Subtype.ext hR)

/-- A closed-point wedge is punctiform iff both summands are punctiform. -/
theorem wedge_punctiform_iff [HasClosedPoint X] [HasClosedPoint Y] :
    PunctiformSpace (ClosedPointWedge X Y) ↔ PunctiformSpace X ∧ PunctiformSpace Y :=
  (Homeomorph.punctiformSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).trans
    wedgeAt_punctiform_iff

/-- A `WedgeAt` at closed basepoints has a countable dispersion set iff both summands do. -/
theorem wedgeAt_hasCountableDispersionSet_iff {x₀ : X} {y₀ : Y}
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    HasCountableDispersionSet (WedgeAt X Y x₀ y₀) ↔
      HasCountableDispersionSet X ∧ HasCountableDispersionSet Y := by
  constructor
  · intro h
    obtain ⟨D, hDc, hDt⟩ := h.exists_set
    refine ⟨⟨WedgeAt.inl ⁻¹' D, hDc.preimage WedgeAt.inl_injective, ?_⟩,
      ⟨WedgeAt.inr ⁻¹' D, hDc.preimage WedgeAt.inr_injective, ?_⟩⟩
    · intro s hs hsc a ha b hb
      have himg : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' s ⊆ Dᶜ := by
        rintro _ ⟨x, hx, rfl⟩; exact hs hx
      exact WedgeAt.inl_injective (hDt _ himg
        (hsc.image _ WedgeAt.continuous_inl.continuousOn) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
    · intro s hs hsc a ha b hb
      have himg : WedgeAt.inr (x₀ := x₀) (y₀ := y₀) '' s ⊆ Dᶜ := by
        rintro _ ⟨y, hy, rfl⟩; exact hs hy
      exact WedgeAt.inr_injective (hDt _ himg
        (hsc.image _ WedgeAt.continuous_inr.continuousOn) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  · rintro ⟨hX, hY⟩
    obtain ⟨D₁, hD₁c, hD₁t⟩ := hX.exists_set
    obtain ⟨D₂, hD₂c, hD₂t⟩ := hY.exists_set
    let D : Set (WedgeAt X Y x₀ y₀) :=
      insert WedgeAt.glue (WedgeAt.inl '' D₁ ∪ WedgeAt.inr '' D₂)
    refine ⟨D, ((hD₁c.image _).union (hD₂c.image _)).insert _, ?_⟩
    intro s hs hsc z₁ hz₁ z₂ hz₂
    have hLopen : IsOpen (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' ({x₀}ᶜ : Set X)) :=
      WedgeAt.isOpen_image_inl_of_notMem hx₀.isOpen_compl (by simp)
    have hRopen : IsOpen (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) '' ({y₀}ᶜ : Set Y)) :=
      WedgeAt.isOpen_image_inr_of_notMem hy₀.isOpen_compl (by simp)
    have hdisj : Disjoint (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' ({x₀}ᶜ : Set X))
        (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) '' ({y₀}ᶜ : Set Y)) := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, _, hxy⟩
      exact hx (WedgeAt.inl_eq_inr_iff.1 hxy.symm).1
    have hcov : s ⊆ WedgeAt.inl '' ({x₀}ᶜ : Set X) ∪ WedgeAt.inr '' ({y₀}ᶜ : Set Y) := by
      intro z hz
      cases z with
      | glue => exact (hs hz (Or.inl rfl)).elim
      | left x => exact Or.inl ⟨x.val, x.property, WedgeAt.inl_of_ne x.property⟩
      | right y => exact Or.inr ⟨y.val, y.property, WedgeAt.inr_of_ne y.property⟩
    have hside : s ⊆ WedgeAt.inl '' ({x₀}ᶜ : Set X) ∨ s ⊆ WedgeAt.inr '' ({y₀}ᶜ : Set Y) := by
      by_contra h
      push Not at h
      obtain ⟨a, ha, haL⟩ := not_subset.1 h.1
      obtain ⟨b, hb, hbR⟩ := not_subset.1 h.2
      have haR : a ∈ WedgeAt.inr (x₀ := x₀) (y₀ := y₀) '' ({y₀}ᶜ : Set Y) :=
        (hcov ha).resolve_left haL
      have hbL : b ∈ WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' ({x₀}ᶜ : Set X) :=
        (hcov hb).resolve_right hbR
      obtain ⟨w, _, hwL, hwR⟩ := hsc _ _ hLopen hRopen hcov ⟨b, hb, hbL⟩ ⟨a, ha, haR⟩
      exact Set.disjoint_left.1 hdisj hwL hwR
    rcases hside with hsL | hsR
    · have hsub : WedgeAt.retractLeft '' s ⊆ D₁ᶜ := by
        rintro _ ⟨z, hz, rfl⟩ hxD₁
        obtain ⟨x, hx, rfl⟩ := hsL hz
        rw [WedgeAt.retractLeft_inl] at hxD₁
        exact hs hz (Or.inr (Or.inl ⟨x, hxD₁, rfl⟩))
      have hss := hD₁t _ hsub (hsc.image _ WedgeAt.continuous_retractLeft.continuousOn)
        ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
      obtain ⟨x₁, _, rfl⟩ := hsL hz₁
      obtain ⟨x₂, _, rfl⟩ := hsL hz₂
      simp only [WedgeAt.retractLeft_inl] at hss
      exact congrArg WedgeAt.inl hss
    · have hsub : WedgeAt.retractRight '' s ⊆ D₂ᶜ := by
        rintro _ ⟨z, hz, rfl⟩ hyD₂
        obtain ⟨y, hy, rfl⟩ := hsR hz
        rw [WedgeAt.retractRight_inr] at hyD₂
        exact hs hz (Or.inr (Or.inr ⟨y, hyD₂, rfl⟩))
      have hss := hD₂t _ hsub (hsc.image _ WedgeAt.continuous_retractRight.continuousOn)
        ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
      obtain ⟨y₁, _, rfl⟩ := hsR hz₁
      obtain ⟨y₂, _, rfl⟩ := hsR hz₂
      simp only [WedgeAt.retractRight_inr] at hss
      exact congrArg WedgeAt.inr hss

/-- A closed-point wedge has a countable dispersion set iff both summands do. -/
theorem wedge_hasCountableDispersionSet_iff [hX : HasClosedPoint X] [hY : HasClosedPoint Y] :
    HasCountableDispersionSet (ClosedPointWedge X Y) ↔
      HasCountableDispersionSet X ∧ HasCountableDispersionSet Y :=
  (Homeomorph.hasCountableDispersionSet_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).trans
    (wedgeAt_hasCountableDispersionSet_iff (ClosedPointWedge.isClosed_canonicalBasepoint hX)
      (ClosedPointWedge.isClosed_canonicalBasepoint hY))

/-- A `WedgeAt` has the fixed-point property iff both summands have the fixed-point property. -/
theorem wedgeAt_fixedPointProperty_iff {x₀ : X} {y₀ : Y} :
    FixedPointProperty (WedgeAt X Y x₀ y₀) ↔ FixedPointProperty X ∧ FixedPointProperty Y := by
  constructor
  · intro _
    refine ⟨⟨fun f hf ↦ ?_⟩, ⟨fun g hg ↦ ?_⟩⟩
    · obtain ⟨z, hz⟩ := FixedPointProperty.out
        (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ∘ f ∘ WedgeAt.retractLeft)
        (WedgeAt.continuous_inl.comp (hf.comp WedgeAt.continuous_retractLeft))
      refine ⟨WedgeAt.retractLeft z, ?_⟩
      have := congrArg WedgeAt.retractLeft hz
      simpa using this
    · obtain ⟨z, hz⟩ := FixedPointProperty.out
        (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ∘ g ∘ WedgeAt.retractRight)
        (WedgeAt.continuous_inr.comp (hg.comp WedgeAt.continuous_retractRight))
      refine ⟨WedgeAt.retractRight z, ?_⟩
      have := congrArg WedgeAt.retractRight hz
      simpa using this
  · rintro ⟨_, _⟩
    refine ⟨fun f hf ↦ ?_⟩
    cases hg : f WedgeAt.glue with
    | glue => exact ⟨WedgeAt.glue, hg⟩
    | left x₁ =>
      obtain ⟨x, hx⟩ := FixedPointProperty.out
        (fun x : X ↦ WedgeAt.retractLeft (f (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) x)))
        (WedgeAt.continuous_retractLeft.comp (hf.comp WedgeAt.continuous_inl))
      cases hfx : f (WedgeAt.inl x) with
      | glue =>
        have hxx₀ : x = x₀ := by simpa [hfx, WedgeAt.retractLeft] using hx.symm
        subst hxx₀
        rw [WedgeAt.inl_base, hg] at hfx
        cases hfx
      | left x' =>
        have hxx' : x = x'.val := by simpa [hfx, WedgeAt.retractLeft] using hx.symm
        subst hxx'
        refine ⟨WedgeAt.inl x'.val, ?_⟩
        rw [hfx, WedgeAt.inl_of_ne x'.property]
      | right y' =>
        have hxx₀ : x = x₀ := by simpa [hfx, WedgeAt.retractLeft] using hx.symm
        subst hxx₀
        rw [WedgeAt.inl_base, hg] at hfx
        cases hfx
    | right y₁ =>
      obtain ⟨y, hy⟩ := FixedPointProperty.out
        (fun y : Y ↦ WedgeAt.retractRight (f (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) y)))
        (WedgeAt.continuous_retractRight.comp (hf.comp WedgeAt.continuous_inr))
      cases hfy : f (WedgeAt.inr y) with
      | glue =>
        have hyy₀ : y = y₀ := by simpa [hfy, WedgeAt.retractRight] using hy.symm
        subst hyy₀
        rw [WedgeAt.inr_base, hg] at hfy
        cases hfy
      | left x' =>
        have hyy₀ : y = y₀ := by simpa [hfy, WedgeAt.retractRight] using hy.symm
        subst hyy₀
        rw [WedgeAt.inr_base, hg] at hfy
        cases hfy
      | right y' =>
        have hyy' : y = y'.val := by simpa [hfy, WedgeAt.retractRight] using hy.symm
        subst hyy'
        refine ⟨WedgeAt.inr y'.val, ?_⟩
        rw [hfy, WedgeAt.inr_of_ne y'.property]

/-- A closed-point wedge has the fixed-point property iff both summands do. -/
theorem wedge_fixedPointProperty_iff [HasClosedPoint X] [HasClosedPoint Y] :
    FixedPointProperty (ClosedPointWedge X Y) ↔ FixedPointProperty X ∧ FixedPointProperty Y :=
  (Homeomorph.fixedPointProperty_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).trans
    wedgeAt_fixedPointProperty_iff

/-- A retract of a contractible space is contractible. -/
private theorem contractible_of_retract {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (i : C(A, B)) (r : C(B, A)) (hri : ∀ a, r (i a) = a) [ContractibleSpace B] :
    ContractibleSpace A := by
  rw [contractible_iff_id_nullhomotopic]
  have hB : (ContinuousMap.id B).Nullhomotopic := id_nullhomotopic B
  have hcomp : (r.comp ((ContinuousMap.id B).comp i)).Nullhomotopic :=
    (hB.comp_left i).comp_right r
  have heq : r.comp ((ContinuousMap.id B).comp i) = ContinuousMap.id A := by
    ext a; exact hri a
  rwa [heq] at hcomp

/-- If a closed-point wedge is contractible, its left summand is contractible. -/
theorem wedge_contractible_left [hX : HasClosedPoint X] [hY : HasClosedPoint Y]
    [ContractibleSpace (ClosedPointWedge X Y)] : ContractibleSpace X := by
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have _ : ContractibleSpace (WedgeAt X Y x₀ y₀) :=
    (Homeomorph.contractibleSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).1
      inferInstance
  exact contractible_of_retract
    ⟨WedgeAt.inl (x₀ := x₀) (y₀ := y₀), WedgeAt.continuous_inl⟩
    ⟨WedgeAt.retractLeft (x₀ := x₀) (y₀ := y₀), WedgeAt.continuous_retractLeft⟩
    WedgeAt.retractLeft_inl

/-- If a closed-point wedge is contractible, its right summand is contractible. -/
theorem wedge_contractible_right [hX : HasClosedPoint X] [hY : HasClosedPoint Y]
    [ContractibleSpace (ClosedPointWedge X Y)] : ContractibleSpace Y := by
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have _ : ContractibleSpace (WedgeAt X Y x₀ y₀) :=
    (Homeomorph.contractibleSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).1
      inferInstance
  exact contractible_of_retract
    ⟨WedgeAt.inr (x₀ := x₀) (y₀ := y₀), WedgeAt.continuous_inr⟩
    ⟨WedgeAt.retractRight (x₀ := x₀) (y₀ := y₀), WedgeAt.continuous_retractRight⟩
    WedgeAt.retractRight_inr

/-- A closed-point wedge of two nowhere locally compact spaces is nowhere locally compact. -/
theorem wedge_nowhereLocallyCompact [hX : HasClosedPoint X] [hY : HasClosedPoint Y]
    [NowhereLocallyCompactSpace X] [NowhereLocallyCompactSpace Y] :
    NowhereLocallyCompactSpace (ClosedPointWedge X Y) := by
  refine (Homeomorph.nowhereLocallyCompactSpace_iff
    (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).2 ?_
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  have hclL : IsClosedEmbedding (WedgeAt.inl (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
    WedgeAt.isClosedEmbedding_inl hy₀
  have hclR : IsClosedEmbedding (WedgeAt.inr (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
    WedgeAt.isClosedEmbedding_inr hx₀
  rw [nowhereLocallyCompactSpace_iff_no_compact_nhds]
  rintro z ⟨K, hKn, hKc⟩
  cases z with
  | glue =>
    have hpre_n : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' K ∈ 𝓝 x₀ :=
      WedgeAt.continuous_inl.continuousAt.preimage_mem_nhds
        (by rw [WedgeAt.inl_base]; exact hKn)
    exact (nowhereLocallyCompactSpace_iff_no_compact_nhds.1 inferInstance) x₀
      ⟨WedgeAt.inl ⁻¹' K, hpre_n, hclL.isCompact_preimage hKc⟩
  | left x =>
    have hpre_n : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' K ∈ 𝓝 x.val :=
      WedgeAt.continuous_inl.continuousAt.preimage_mem_nhds
        (by rw [WedgeAt.inl_of_ne x.property]; exact hKn)
    exact (nowhereLocallyCompactSpace_iff_no_compact_nhds.1 inferInstance) x.val
      ⟨WedgeAt.inl ⁻¹' K, hpre_n, hclL.isCompact_preimage hKc⟩
  | right y =>
    have hpre_n : WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' K ∈ 𝓝 y.val :=
      WedgeAt.continuous_inr.continuousAt.preimage_mem_nhds
        (by rw [WedgeAt.inr_of_ne y.property]; exact hKn)
    exact (nowhereLocallyCompactSpace_iff_no_compact_nhds.1 inferInstance) y.val
      ⟨WedgeAt.inr ⁻¹' K, hpre_n, hclR.isCompact_preimage hKc⟩

/-- If the left summand is a nontrivial locally compact space with a closed point, the
closed-point wedge is not nowhere locally compact. -/
theorem wedge_not_nowhereLocallyCompact_of_locallyCompact_left [hX : HasClosedPoint X]
    [hY : HasClosedPoint Y] [Nontrivial X] [LocallyCompactSpace X] :
    ¬NowhereLocallyCompactSpace (ClosedPointWedge X Y) := by
  intro hnlc
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hnlc' : NowhereLocallyCompactSpace (WedgeAt X Y x₀ y₀) :=
    (Homeomorph.nowhereLocallyCompactSpace_iff
      (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).1 hnlc
  obtain ⟨x, hxne⟩ := exists_ne x₀
  have hopen : IsOpen ({x₀}ᶜ : Set X) :=
    (ClosedPointWedge.isClosed_canonicalBasepoint hX).isOpen_compl
  obtain ⟨K, hKn, hKsub, hKc⟩ :=
    LocallyCompactSpace.local_compact_nhds x {x₀}ᶜ (hopen.mem_nhds hxne)
  obtain ⟨U, hUK, hUo, hxU⟩ := mem_nhds_iff.1 hKn
  have hx₀U : x₀ ∉ U := fun h ↦ hKsub (hUK h) rfl
  have hUo' : IsOpen (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' U) :=
    WedgeAt.isOpen_image_inl_of_notMem hUo hx₀U
  have hKn' : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' K ∈ 𝓝 (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) x) :=
    mem_nhds_iff.2 ⟨WedgeAt.inl '' U, image_mono hUK, hUo', ⟨x, hxU, rfl⟩⟩
  exact (nowhereLocallyCompactSpace_iff_no_compact_nhds.1 hnlc') (WedgeAt.inl x)
    ⟨WedgeAt.inl '' K, hKn', hKc.image WedgeAt.continuous_inl⟩

/-- If the right summand is a nontrivial locally compact space with a closed point, the
closed-point wedge is not nowhere locally compact. -/
theorem wedge_not_nowhereLocallyCompact_of_locallyCompact_right [hX : HasClosedPoint X]
    [hY : HasClosedPoint Y] [Nontrivial Y] [LocallyCompactSpace Y] :
    ¬NowhereLocallyCompactSpace (ClosedPointWedge X Y) := by
  intro hnlc
  have hnlc' : NowhereLocallyCompactSpace (WedgeAt Y X
      (ClosedPointWedge.canonicalBasepoint hY) (ClosedPointWedge.canonicalBasepoint hX)) :=
    (Homeomorph.nowhereLocallyCompactSpace_iff
      ((ClosedPointWedge.equivWedgeAt (X := X) (Y := Y)).trans WedgeAt.swapHomeomorph)).1 hnlc
  have hnlc'' : NowhereLocallyCompactSpace (ClosedPointWedge Y X) :=
    (Homeomorph.nowhereLocallyCompactSpace_iff
      (ClosedPointWedge.equivWedgeAt (X := Y) (Y := X))).2 hnlc'
  exact wedge_not_nowhereLocallyCompact_of_locallyCompact_left (X := Y) (Y := X) hnlc''

/-- A closed-point wedge of two spaces without isolated points has no isolated points. -/
theorem wedge_not_hasIsolatedPoint [hX : HasClosedPoint X] [hY : HasClosedPoint Y]
    (hXno : ¬HasIsolatedPoint X) (hYno : ¬HasIsolatedPoint Y) :
    ¬HasIsolatedPoint (ClosedPointWedge X Y) := by
  intro h
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have h' : HasIsolatedPoint (WedgeAt X Y x₀ y₀) :=
    (Homeomorph.hasIsolatedPoint_iff
      (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).1 h
  obtain ⟨z, hz⟩ := HasIsolatedPoint.exists_isOpen_singleton (X := WedgeAt X Y x₀ y₀)
  cases z with
  | glue =>
    have heq : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' ({WedgeAt.glue} : Set (WedgeAt X Y x₀ y₀)) =
        {x₀} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hx; exact WedgeAt.inl_injective (hx.trans WedgeAt.inl_base.symm)
      · rintro rfl; exact WedgeAt.inl_base
    exact hXno ⟨x₀, heq ▸ hz.preimage WedgeAt.continuous_inl⟩
  | left x =>
    have heq : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' ({WedgeAt.left x} : Set (WedgeAt X Y x₀ y₀)) =
        {x.val} := by
      ext a
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro ha; exact WedgeAt.inl_injective (ha.trans (WedgeAt.inl_of_ne x.property).symm)
      · rintro rfl; exact WedgeAt.inl_of_ne x.property
    exact hXno ⟨x.val, heq ▸ hz.preimage WedgeAt.continuous_inl⟩
  | right y =>
    have heq : WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' ({WedgeAt.right y} : Set (WedgeAt X Y x₀ y₀)) =
        {y.val} := by
      ext b
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hb; exact WedgeAt.inr_injective (hb.trans (WedgeAt.inr_of_ne y.property).symm)
      · rintro rfl; exact WedgeAt.inr_of_ne y.property
    exact hYno ⟨y.val, heq ▸ hz.preimage WedgeAt.continuous_inr⟩

/-- A `WedgeAt` at closed basepoints has covering dimension at most `n` iff both summands do. -/
theorem wedgeAt_coveringDimLe_iff {x₀ : X} {y₀ : Y}
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) (n : ℕ) :
    CoveringDimLe (WedgeAt X Y x₀ y₀) n ↔ CoveringDimLe X n ∧ CoveringDimLe Y n := by
  classical
  constructor
  · intro h
    exact ⟨coveringDimLe_of_isClosedEmbedding (WedgeAt.isClosedEmbedding_inl hy₀) h,
      coveringDimLe_of_isClosedEmbedding (WedgeAt.isClosedEmbedding_inr hx₀) h⟩
  · rintro ⟨hX, hY⟩ m U hUo hUcov
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hUcov ▸ mem_univ (WedgeAt.glue : WedgeAt X Y x₀ y₀))
    let UX : Fin m → Set X := fun i ↦
      if i = i₀ then WedgeAt.inl ⁻¹' U i else (WedgeAt.inl ⁻¹' U i) \ {x₀}
    let UY : Fin m → Set Y := fun i ↦
      if i = i₀ then WedgeAt.inr ⁻¹' U i else (WedgeAt.inr ⁻¹' U i) \ {y₀}
    have hUXo : ∀ i, IsOpen (UX i) := fun i ↦ by
      by_cases h : i = i₀
      · simp only [UX, h, ↓reduceIte]; exact (hUo i₀).preimage WedgeAt.continuous_inl
      · simp only [UX, h, ↓reduceIte]; exact ((hUo i).preimage WedgeAt.continuous_inl).sdiff hx₀
    have hUYo : ∀ i, IsOpen (UY i) := fun i ↦ by
      by_cases h : i = i₀
      · simp only [UY, h, ↓reduceIte]; exact (hUo i₀).preimage WedgeAt.continuous_inr
      · simp only [UY, h, ↓reduceIte]; exact ((hUo i).preimage WedgeAt.continuous_inr).sdiff hy₀
    have hUXcov : (⋃ i, UX i) = univ := eq_univ_of_forall fun x ↦ by
      by_cases hx : x = x₀
      · subst hx
        exact mem_iUnion.2 ⟨i₀, by simp [UX, hi₀]⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUcov ▸ mem_univ (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) x))
        refine mem_iUnion.2 ⟨i, ?_⟩
        by_cases h : i = i₀
        · subst h; simpa [UX] using hi
        · simp [UX, h, hi, hx]
    have hUYcov : (⋃ i, UY i) = univ := eq_univ_of_forall fun y ↦ by
      by_cases hy : y = y₀
      · subst hy
        exact mem_iUnion.2 ⟨i₀, by simp [UY, hi₀]⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUcov ▸ mem_univ (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) y))
        refine mem_iUnion.2 ⟨i, ?_⟩
        by_cases h : i = i₀
        · subst h; simpa [UY] using hi
        · simp [UY, h, hi, hy]
    obtain ⟨VX, hVXo, hVXU, hVXcov, hVXord⟩ := hX m UX hUXo hUXcov
    obtain ⟨VY, hVYo, hVYU, hVYcov, hVYord⟩ := hY m UY hUYo hUYcov
    have hx₀_not : ∀ i, i ≠ i₀ → x₀ ∉ VX i := fun i hne hx ↦ by
      have := hVXU i hx
      simp [UX, hne] at this
    have hy₀_not : ∀ i, i ≠ i₀ → y₀ ∉ VY i := fun i hne hy ↦ by
      have := hVYU i hy
      simp [UY, hne] at this
    have hx₀_mem : x₀ ∈ VX i₀ := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hVXcov ▸ mem_univ x₀)
      by_cases h : i = i₀
      · exact h ▸ hi
      · exact (hx₀_not i h hi).elim
    have hy₀_mem : y₀ ∈ VY i₀ := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hVYcov ▸ mem_univ y₀)
      by_cases h : i = i₀
      · exact h ▸ hi
      · exact (hy₀_not i h hi).elim
    let V : Fin m → Set (WedgeAt X Y x₀ y₀) := fun i ↦
      WedgeAt.inl '' VX i ∪ WedgeAt.inr '' VY i
    refine ⟨V, fun i ↦ ?_, ?_, ?_, ?_⟩
    · by_cases h : i = i₀
      · subst h
        exact WedgeAt.isOpen_union_image (hVXo i) (hVYo i) hx₀_mem hy₀_mem
      · exact (WedgeAt.isOpen_image_inl_of_notMem (hVXo i) (hx₀_not i h)).union
          (WedgeAt.isOpen_image_inr_of_notMem (hVYo i) (hy₀_not i h))
    · rintro i z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · have hmem := hVXU i hx
        by_cases h : i = i₀
        · subst h; simpa [UX] using hmem
        · simp only [UX, h, ↓reduceIte] at hmem; exact hmem.1
      · have hmem := hVYU i hy
        by_cases h : i = i₀
        · subst h; simpa [UY] using hmem
        · simp only [UY, h, ↓reduceIte] at hmem; exact hmem.1
    · refine eq_univ_of_forall fun z ↦ ?_
      cases z with
      | glue => exact mem_iUnion.2 ⟨i₀, Or.inl ⟨x₀, hx₀_mem, WedgeAt.inl_base⟩⟩
      | left x =>
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hVXcov ▸ mem_univ x.val)
        exact mem_iUnion.2 ⟨i, Or.inl ⟨x.val, hi, WedgeAt.inl_of_ne x.property⟩⟩
      | right y =>
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hVYcov ▸ mem_univ y.val)
        exact mem_iUnion.2 ⟨i, Or.inr ⟨y.val, hi, WedgeAt.inr_of_ne y.property⟩⟩
    · intro z
      cases z with
      | glue =>
        have heq : {i : Fin m | WedgeAt.glue ∈ V i} = {i₀} := by
          ext i
          simp only [mem_ofPred_eq, mem_singleton_iff, V, mem_union, mem_image]
          constructor
          · rintro (⟨x, hx, hxeq⟩ | ⟨y, hy, hyeq⟩)
            · have hxx₀ : x = x₀ := WedgeAt.inl_injective (hxeq.trans WedgeAt.inl_base.symm)
              subst hxx₀
              by_contra hne
              exact hx₀_not i hne hx
            · have hyy₀ : y = y₀ := WedgeAt.inr_injective (hyeq.trans WedgeAt.inr_base.symm)
              subst hyy₀
              by_contra hne
              exact hy₀_not i hne hy
          · rintro rfl
            exact Or.inl ⟨x₀, hx₀_mem, WedgeAt.inl_base⟩
        rw [heq, ncard_singleton]
        exact Nat.le_add_left 1 n
      | left x =>
        have heq : {i : Fin m | WedgeAt.left x ∈ V i} = {i : Fin m | x.val ∈ VX i} := by
          ext i
          simp only [mem_ofPred_eq, V, mem_union, mem_image]
          constructor
          · rintro (⟨a, ha, haeq⟩ | ⟨b, _, hbeq⟩)
            · have hax : a = x.val :=
                WedgeAt.inl_injective (haeq.trans (WedgeAt.inl_of_ne x.property).symm)
              exact hax ▸ ha
            · exfalso
              have := WedgeAt.inl_eq_inr_iff.1 ((WedgeAt.inl_of_ne x.property).trans hbeq.symm)
              exact x.property this.1
          · intro hx
            exact Or.inl ⟨x.val, hx, WedgeAt.inl_of_ne x.property⟩
        rw [heq]
        exact hVXord x.val
      | right y =>
        have heq : {i : Fin m | WedgeAt.right y ∈ V i} = {i : Fin m | y.val ∈ VY i} := by
          ext i
          simp only [mem_ofPred_eq, V, mem_union, mem_image]
          constructor
          · rintro (⟨a, _, haeq⟩ | ⟨b, hb, hbeq⟩)
            · exfalso
              have := WedgeAt.inl_eq_inr_iff.1 (haeq.trans (WedgeAt.inr_of_ne y.property).symm)
              exact y.property this.2
            · have hby : b = y.val :=
                WedgeAt.inr_injective (hbeq.trans (WedgeAt.inr_of_ne y.property).symm)
              exact hby ▸ hb
          · intro hy
            exact Or.inr ⟨y.val, hy, WedgeAt.inr_of_ne y.property⟩
        rw [heq]
        exact hVYord y.val

/-- A closed-point wedge has covering dimension at most `n` iff both summands do. -/
theorem wedge_coveringDimLe_iff [hX : HasClosedPoint X] [hY : HasClosedPoint Y] (n : ℕ) :
    CoveringDimLe (ClosedPointWedge X Y) n ↔ CoveringDimLe X n ∧ CoveringDimLe Y n :=
  ⟨fun h ↦ (wedgeAt_coveringDimLe_iff (ClosedPointWedge.isClosed_canonicalBasepoint hX)
      (ClosedPointWedge.isClosed_canonicalBasepoint hY) n).1
      (Homeomorph.coveringDimLe_of_homeomorph (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y)) h),
   fun h ↦ Homeomorph.coveringDimLe_of_homeomorph
      (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y)).symm
      ((wedgeAt_coveringDimLe_iff (ClosedPointWedge.isClosed_canonicalBasepoint hX)
        (ClosedPointWedge.isClosed_canonicalBasepoint hY) n).2 h)⟩

/-- A closed-point wedge has dimension at most one iff both summands do. -/
theorem wedge_dimAtMostOne_iff [HasClosedPoint X] [HasClosedPoint Y] :
    DimAtMostOneSpace (ClosedPointWedge X Y) ↔ DimAtMostOneSpace X ∧ DimAtMostOneSpace Y :=
  ⟨fun ⟨h⟩ ↦ let ⟨hX, hY⟩ := (wedge_coveringDimLe_iff 1).1 h; ⟨⟨hX⟩, ⟨hY⟩⟩,
   fun ⟨⟨hX⟩, ⟨hY⟩⟩ ↦ ⟨(wedge_coveringDimLe_iff 1).2 ⟨hX, hY⟩⟩⟩

/-- A closed-point wedge is finite-dimensional iff both summands are finite-dimensional. -/
theorem wedge_finiteDimensional_iff [HasClosedPoint X] [HasClosedPoint Y] :
    FiniteDimensionalSpace (ClosedPointWedge X Y) ↔
      FiniteDimensionalSpace X ∧ FiniteDimensionalSpace Y := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨hX, hY⟩ := (wedge_coveringDimLe_iff n).1 hn
    exact ⟨⟨n, hX⟩, ⟨n, hY⟩⟩
  · rintro ⟨⟨n₁, hX⟩, ⟨n₂, hY⟩⟩
    exact ⟨max n₁ n₂, (wedge_coveringDimLe_iff (max n₁ n₂)).2
      ⟨hX.mono (le_max_left _ _), hY.mono (le_max_right _ _)⟩⟩

/-- A closed-point wedge is countable-dimensional iff both summands are countable-dimensional. -/
theorem wedge_countableDimensional_iff [hX : HasClosedPoint X] [hY : HasClosedPoint Y] :
    CountableDimensionalSpace (ClosedPointWedge X Y) ↔
      CountableDimensionalSpace X ∧ CountableDimensionalSpace Y := by
  rw [Homeomorph.countableDimensionalSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  have hclL := WedgeAt.isClosedEmbedding_inl (X := X) (x₀ := x₀) hy₀
  have hclR := WedgeAt.isClosedEmbedding_inr (Y := Y) (y₀ := y₀) hx₀
  constructor
  · intro _
    exact ⟨countableDimensionalSpace_of_isEmbedding hclL.isEmbedding,
      countableDimensionalSpace_of_isEmbedding hclR.isEmbedding⟩
  · rintro ⟨hXcd, hYcd⟩
    obtain ⟨A, hAcov, hAzd⟩ := hXcd.out
    obtain ⟨B, hBcov, hBzd⟩ := hYcd.out
    let C : ℕ → Set (WedgeAt X Y x₀ y₀) := fun n ↦
      match n with
      | 0 => {WedgeAt.glue}
      | k + 1 => if k % 2 = 0 then WedgeAt.inl '' A (k / 2) else WedgeAt.inr '' B (k / 2)
    refine ⟨C, ?_, fun n ↦ ?_⟩
    · refine eq_univ_of_forall fun z ↦ ?_
      cases z with
      | glue => exact mem_iUnion.2 ⟨0, rfl⟩
      | left x =>
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hAcov ▸ mem_univ x.val)
        refine mem_iUnion.2 ⟨2 * k + 1, ?_⟩
        have hmod : (2 * k) % 2 = 0 := by omega
        have hdiv : (2 * k) / 2 = k := by omega
        change WedgeAt.left x ∈ if (2 * k) % 2 = 0 then WedgeAt.inl '' A ((2 * k) / 2) else _
        simp only [hmod, ↓reduceIte, hdiv]
        exact ⟨x.val, hk, WedgeAt.inl_of_ne x.property⟩
      | right y =>
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hBcov ▸ mem_univ y.val)
        refine mem_iUnion.2 ⟨2 * k + 2, ?_⟩
        have hmod : ¬ (2 * k + 1) % 2 = 0 := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        change WedgeAt.right y ∈
          if (2 * k + 1) % 2 = 0 then _ else WedgeAt.inr '' B ((2 * k + 1) / 2)
        simp only [hmod, ↓reduceIte, hdiv]
        exact ⟨y.val, hk, WedgeAt.inr_of_ne y.property⟩
    · cases n with
      | zero =>
        have _ : Subsingleton (C 0) :=
          ⟨fun a b ↦ Subtype.ext ((mem_singleton_iff.1 a.property).trans
            (mem_singleton_iff.1 b.property).symm)⟩
        infer_instance
      | succ k =>
        by_cases heven : k % 2 = 0
        · have hCeq : C (k + 1) = WedgeAt.inl '' A (k / 2) := by simp [C, heven]
          have _ : ZeroDimensionalSpace (A (k / 2)) := hAzd (k / 2)
          have hpre : ∀ z : C (k + 1), ∃ x ∈ A (k / 2), WedgeAt.inl x = z.val := fun ⟨z, hz⟩ ↦ by
            rw [hCeq] at hz; exact hz
          let e : A (k / 2) ≃ₜ C (k + 1) :=
            { toFun := fun x ↦ ⟨WedgeAt.inl x.val, hCeq ▸ ⟨x.val, x.property, rfl⟩⟩
              invFun := fun z ↦ ⟨(hpre z).choose, (hpre z).choose_spec.1⟩
              left_inv := fun x ↦ Subtype.ext (WedgeAt.inl_injective (hpre _).choose_spec.2)
              right_inv := fun z ↦ Subtype.ext (hpre z).choose_spec.2
              continuous_toFun :=
                (WedgeAt.continuous_inl.comp continuous_subtype_val).subtype_mk _
              continuous_invFun := by
                rw [continuous_induced_rng, hclL.isEmbedding.continuous_iff]
                have hcomp : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ∘
                    (fun z : C (k + 1) ↦ (hpre z).choose) = Subtype.val := by
                  funext z; exact (hpre z).choose_spec.2
                change Continuous (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ∘
                  fun z : C (k + 1) ↦ (hpre z).choose)
                rw [hcomp]
                exact continuous_subtype_val }
          exact (Homeomorph.zeroDimensionalSpace_iff e).1 inferInstance
        · have hCeq : C (k + 1) = WedgeAt.inr '' B (k / 2) := by simp [C, heven]
          have _ : ZeroDimensionalSpace (B (k / 2)) := hBzd (k / 2)
          have hpre : ∀ z : C (k + 1), ∃ y ∈ B (k / 2), WedgeAt.inr y = z.val := fun ⟨z, hz⟩ ↦ by
            rw [hCeq] at hz; exact hz
          let e : B (k / 2) ≃ₜ C (k + 1) :=
            { toFun := fun y ↦ ⟨WedgeAt.inr y.val, hCeq ▸ ⟨y.val, y.property, rfl⟩⟩
              invFun := fun z ↦ ⟨(hpre z).choose, (hpre z).choose_spec.1⟩
              left_inv := fun y ↦ Subtype.ext (WedgeAt.inr_injective (hpre _).choose_spec.2)
              right_inv := fun z ↦ Subtype.ext (hpre z).choose_spec.2
              continuous_toFun :=
                (WedgeAt.continuous_inr.comp continuous_subtype_val).subtype_mk _
              continuous_invFun := by
                rw [continuous_induced_rng, hclR.isEmbedding.continuous_iff]
                have hcomp : WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ∘
                    (fun z : C (k + 1) ↦ (hpre z).choose) = Subtype.val := by
                  funext z; exact (hpre z).choose_spec.2
                change Continuous (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ∘
                  fun z : C (k + 1) ↦ (hpre z).choose)
                rw [hcomp]
                exact continuous_subtype_val }
          exact (Homeomorph.zeroDimensionalSpace_iff e).1 inferInstance

/-- Helper gluing separators on `X` and `Y` into a separator on `WedgeAt X Y x₀ y₀`. -/
private theorem wedgeAt_glue_separator {x₀ : X} {y₀ : Y}
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y))
    {A B : Set (WedgeAt X Y x₀ y₀)} [Decidable (WedgeAt.glue ∈ B)] (hAB : Disjoint A B)
    {LX : Set X} {LY : Set Y}
    (hLX : IsPartitionBetween LX
      (if WedgeAt.glue ∈ B then WedgeAt.inl ⁻¹' A else insert x₀ (WedgeAt.inl ⁻¹' A))
      (WedgeAt.inl ⁻¹' B))
    (hLY : IsPartitionBetween LY
      (if WedgeAt.glue ∈ B then WedgeAt.inr ⁻¹' A else insert y₀ (WedgeAt.inr ⁻¹' A))
      (WedgeAt.inr ⁻¹' B)) :
    IsPartitionBetween (WedgeAt.inl '' LX ∪ WedgeAt.inr '' LY) A B := by
  have hclL := WedgeAt.isClosedEmbedding_inl (X := X) (x₀ := x₀) hy₀
  have hclR := WedgeAt.isClosedEmbedding_inr (Y := Y) (y₀ := y₀) hx₀
  obtain ⟨hLXc, UX, VX, hUXo, hVXo, hUVX, hAUX, hBVX, hUVLX⟩ := hLX
  obtain ⟨hLYc, UY, VY, hUYo, hVYo, hUVY, hAUY, hBVY, hUVLY⟩ := hLY
  have hglue_side : (x₀ ∈ UX ∧ y₀ ∈ UY ∧ x₀ ∉ VX ∧ y₀ ∉ VY) ∨
      (x₀ ∈ VX ∧ y₀ ∈ VY ∧ x₀ ∉ UX ∧ y₀ ∉ UY) := by
    by_cases hB : WedgeAt.glue ∈ B
    · right
      have hxV : x₀ ∈ VX := hBVX (by change WedgeAt.inl x₀ ∈ B; rwa [WedgeAt.inl_base])
      have hyV : y₀ ∈ VY := hBVY (by change WedgeAt.inr y₀ ∈ B; rwa [WedgeAt.inr_base])
      exact ⟨hxV, hyV, fun hxU ↦ Set.disjoint_left.1 hUVX hxU hxV,
        fun hyU ↦ Set.disjoint_left.1 hUVY hyU hyV⟩
    · left
      have hxU : x₀ ∈ UX := hAUX (by simp [hB])
      have hyU : y₀ ∈ UY := hAUY (by simp [hB])
      exact ⟨hxU, hyU, fun hxV ↦ Set.disjoint_left.1 hUVX hxU hxV,
        fun hyV ↦ Set.disjoint_left.1 hUVY hyU hyV⟩
  refine ⟨(hclL.isClosedMap _ hLXc).union (hclR.isClosedMap _ hLYc),
    WedgeAt.inl '' UX ∪ WedgeAt.inr '' UY, WedgeAt.inl '' VX ∪ WedgeAt.inr '' VY,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hglue_side with ⟨hxU, hyU, _, _⟩ | ⟨_, _, hxU, hyU⟩
    · exact WedgeAt.isOpen_union_image hUXo hUYo hxU hyU
    · exact (WedgeAt.isOpen_image_inl_of_notMem hUXo hxU).union
        (WedgeAt.isOpen_image_inr_of_notMem hUYo hyU)
  · rcases hglue_side with ⟨_, _, hxV, hyV⟩ | ⟨hxV, hyV, _, _⟩
    · exact (WedgeAt.isOpen_image_inl_of_notMem hVXo hxV).union
        (WedgeAt.isOpen_image_inr_of_notMem hVYo hyV)
    · exact WedgeAt.isOpen_union_image hVXo hVYo hxV hyV
  · refine Set.disjoint_left.2 ?_
    rintro z (⟨x, hxU, rfl⟩ | ⟨y, hyU, rfl⟩) (⟨x', hx'V, hEq⟩ | ⟨y', hy'V, hEq⟩)
    · exact Set.disjoint_left.1 hUVX hxU (WedgeAt.inl_injective hEq ▸ hx'V)
    · obtain ⟨rfl, rfl⟩ := WedgeAt.inl_eq_inr_iff.1 hEq.symm
      rcases hglue_side with ⟨_, _, _, hyV⟩ | ⟨_, _, hxU', _⟩
      · exact hyV hy'V
      · exact hxU' hxU
    · obtain ⟨rfl, rfl⟩ := WedgeAt.inl_eq_inr_iff.1 hEq
      rcases hglue_side with ⟨_, _, hxV, _⟩ | ⟨_, _, _, hyU'⟩
      · exact hxV hx'V
      · exact hyU' hyU
    · exact Set.disjoint_left.1 hUVY hyU (WedgeAt.inr_injective hEq ▸ hy'V)
  · intro z hz
    cases z with
    | glue =>
      have hnotB : WedgeAt.glue ∉ B := Set.disjoint_left.1 hAB hz
      exact Or.inl ⟨x₀, hAUX (by simp [hnotB]), WedgeAt.inl_base⟩
    | left x =>
      have hxA : x.val ∈ if WedgeAt.glue ∈ B then WedgeAt.inl (y₀ := y₀) ⁻¹' A
          else insert x₀ (WedgeAt.inl ⁻¹' A) := by
        by_cases hB : WedgeAt.glue ∈ B
        · simp [hB, WedgeAt.inl_of_ne x.property, hz]
        · simp only [hB, ↓reduceIte]
          exact Or.inr (by simpa [WedgeAt.inl_of_ne x.property] using hz)
      exact Or.inl ⟨x.val, hAUX hxA, WedgeAt.inl_of_ne x.property⟩
    | right y =>
      have hyA : y.val ∈ if WedgeAt.glue ∈ B then WedgeAt.inr (x₀ := x₀) ⁻¹' A
          else insert y₀ (WedgeAt.inr ⁻¹' A) := by
        by_cases hB : WedgeAt.glue ∈ B
        · simp [hB, WedgeAt.inr_of_ne y.property, hz]
        · simp only [hB, ↓reduceIte]
          exact Or.inr (by simpa [WedgeAt.inr_of_ne y.property] using hz)
      exact Or.inr ⟨y.val, hAUY hyA, WedgeAt.inr_of_ne y.property⟩
  · intro z hz
    cases z with
    | glue =>
      exact Or.inl ⟨x₀, hBVX (by change WedgeAt.inl x₀ ∈ B; rwa [WedgeAt.inl_base]),
        WedgeAt.inl_base⟩
    | left x =>
      exact Or.inl ⟨x.val, hBVX (by simpa [WedgeAt.inl_of_ne x.property] using hz),
        WedgeAt.inl_of_ne x.property⟩
    | right y =>
      exact Or.inr ⟨y.val, hBVY (by simpa [WedgeAt.inr_of_ne y.property] using hz),
        WedgeAt.inr_of_ne y.property⟩
  · ext z
    cases z with
    | glue =>
      have hxL : x₀ ∉ LX := by
        have h1 : x₀ ∈ UX ∪ VX := by
          rcases hglue_side with ⟨hxU, _, _, _⟩ | ⟨hxV, _, _, _⟩
          · exact Or.inl hxU
          · exact Or.inr hxV
        rw [hUVLX] at h1; exact h1
      have hyL : y₀ ∉ LY := by
        have h1 : y₀ ∈ UY ∪ VY := by
          rcases hglue_side with ⟨_, hyU, _, _⟩ | ⟨_, hyV, _, _⟩
          · exact Or.inl hyU
          · exact Or.inr hyV
        rw [hUVLY] at h1; exact h1
      have hmemL : (WedgeAt.glue : WedgeAt X Y x₀ y₀) ∉
          WedgeAt.inl '' LX ∪ WedgeAt.inr '' LY := by
        rintro (⟨x, hx, hEq⟩ | ⟨y, hy, hEq⟩)
        · exact hxL (WedgeAt.inl_injective (hEq.trans WedgeAt.inl_base.symm) ▸ hx)
        · exact hyL (WedgeAt.inr_injective (hEq.trans WedgeAt.inr_base.symm) ▸ hy)
      have hmemUV : (WedgeAt.glue : WedgeAt X Y x₀ y₀) ∈
          (WedgeAt.inl '' UX ∪ WedgeAt.inr '' UY) ∪
            (WedgeAt.inl '' VX ∪ WedgeAt.inr '' VY) := by
        rcases hglue_side with ⟨hxU, _, _, _⟩ | ⟨hxV, _, _, _⟩
        · exact Or.inl (Or.inl ⟨x₀, hxU, WedgeAt.inl_base⟩)
        · exact Or.inr (Or.inl ⟨x₀, hxV, WedgeAt.inl_base⟩)
      exact iff_of_true hmemUV hmemL
    | left x =>
      have hmemX : x.val ∈ UX ∪ VX ↔ x.val ∉ LX := by
        simpa only [mem_compl_iff] using Set.ext_iff.1 hUVLX x.val
      have hnotR : ∀ S : Set Y, WedgeAt.left x ∉ WedgeAt.inr (x₀ := x₀) (y₀ := y₀) '' S := by
        rintro S ⟨y, _, hEq⟩
        exact x.property
          (WedgeAt.inl_eq_inr_iff.1 ((WedgeAt.inl_of_ne x.property).trans hEq.symm)).1
      have hmemI : ∀ S : Set X,
          WedgeAt.left x ∈ WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' S ↔ x.val ∈ S := fun S ↦ by
        rw [← WedgeAt.inl_of_ne x.property, WedgeAt.inl_injective.mem_set_image]
      simp only [mem_union, mem_compl_iff, hnotR, or_false, hmemI]
      exact hmemX
    | right y =>
      have hmemY : y.val ∈ UY ∪ VY ↔ y.val ∉ LY := by
        simpa only [mem_compl_iff] using Set.ext_iff.1 hUVLY y.val
      have hnotL : ∀ S : Set X, WedgeAt.right y ∉ WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' S := by
        rintro S ⟨x, _, hEq⟩
        exact y.property
          (WedgeAt.inl_eq_inr_iff.1 (hEq.trans (WedgeAt.inr_of_ne y.property).symm)).2
      have hmemI : ∀ S : Set Y,
          WedgeAt.right y ∈ WedgeAt.inr (x₀ := x₀) (y₀ := y₀) '' S ↔ y.val ∈ S := fun S ↦ by
        rw [← WedgeAt.inr_of_ne y.property, WedgeAt.inr_injective.mem_set_image]
      simp only [mem_union, mem_compl_iff, hnotL, false_or, hmemI]
      exact hmemY

/-- A closed-point wedge is weakly infinite-dimensional iff both summands are. -/
theorem wedge_weaklyInfiniteDimensional_iff [hX : HasClosedPoint X] [hY : HasClosedPoint Y] :
    WeaklyInfiniteDimensionalSpace (ClosedPointWedge X Y) ↔
      WeaklyInfiniteDimensionalSpace X ∧ WeaklyInfiniteDimensionalSpace Y := by
  classical
  rw [Homeomorph.weaklyInfiniteDimensionalSpace_iff
    (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))]
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ : IsClosed ({x₀} : Set X) := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ : IsClosed ({y₀} : Set Y) := ClosedPointWedge.isClosed_canonicalBasepoint hY
  have hclL := WedgeAt.isClosedEmbedding_inl (X := X) (x₀ := x₀) hy₀
  have hclR := WedgeAt.isClosedEmbedding_inr (Y := Y) (y₀ := y₀) hx₀
  constructor
  · intro _
    exact ⟨weaklyInfiniteDimensionalSpace_of_isClosedEmbedding hclL,
      weaklyInfiniteDimensionalSpace_of_isClosedEmbedding hclR⟩
  · rintro ⟨_, _⟩
    refine ⟨fun A B hAB ↦ ?_⟩
    let AX : ℕ → Set X := fun n ↦
      if WedgeAt.glue ∈ B n then WedgeAt.inl ⁻¹' A n else insert x₀ (WedgeAt.inl ⁻¹' A n)
    let BX : ℕ → Set X := fun n ↦ WedgeAt.inl ⁻¹' B n
    let AY : ℕ → Set Y := fun n ↦
      if WedgeAt.glue ∈ B n then WedgeAt.inr ⁻¹' A n else insert y₀ (WedgeAt.inr ⁻¹' A n)
    let BY : ℕ → Set Y := fun n ↦ WedgeAt.inr ⁻¹' B n
    have hABX : ∀ n, IsClosed (AX n) ∧ IsClosed (BX n) ∧ Disjoint (AX n) (BX n) := fun n ↦ by
      have hAc : IsClosed (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' A n) :=
        (hAB n).1.preimage WedgeAt.continuous_inl
      have hBc : IsClosed (BX n) := (hAB n).2.1.preimage WedgeAt.continuous_inl
      have hdis : Disjoint (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) ⁻¹' A n) (BX n) :=
        (hAB n).2.2.preimage WedgeAt.inl
      by_cases hB : WedgeAt.glue ∈ B n
      · simp only [AX, hB, ↓reduceIte]
        exact ⟨hAc, hBc, hdis⟩
      · simp only [AX, hB, ↓reduceIte]
        refine ⟨hx₀.union hAc, hBc, Set.disjoint_left.2 fun x hx1 hx2 ↦ ?_⟩
        rcases hx1 with rfl | hxA
        · exact hB (by rw [← WedgeAt.inl_base (x₀ := x₀) (y₀ := y₀)]; exact hx2)
        · exact Set.disjoint_left.1 hdis hxA hx2
    have hABY : ∀ n, IsClosed (AY n) ∧ IsClosed (BY n) ∧ Disjoint (AY n) (BY n) := fun n ↦ by
      have hAc : IsClosed (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' A n) :=
        (hAB n).1.preimage WedgeAt.continuous_inr
      have hBc : IsClosed (BY n) := (hAB n).2.1.preimage WedgeAt.continuous_inr
      have hdis : Disjoint (WedgeAt.inr (x₀ := x₀) (y₀ := y₀) ⁻¹' A n) (BY n) :=
        (hAB n).2.2.preimage WedgeAt.inr
      by_cases hB : WedgeAt.glue ∈ B n
      · simp only [AY, hB, ↓reduceIte]
        exact ⟨hAc, hBc, hdis⟩
      · simp only [AY, hB, ↓reduceIte]
        refine ⟨hy₀.union hAc, hBc, Set.disjoint_left.2 fun y hy1 hy2 ↦ ?_⟩
        rcases hy1 with rfl | hyA
        · exact hB (by rw [← WedgeAt.inr_base (x₀ := x₀) (y₀ := y₀)]; exact hy2)
        · exact Set.disjoint_left.1 hdis hyA hy2
    obtain ⟨LX, hLX, hLXe⟩ := WeaklyInfiniteDimensionalSpace.out AX BX hABX
    obtain ⟨LY, hLY, hLYe⟩ := WeaklyInfiniteDimensionalSpace.out AY BY hABY
    refine ⟨fun n ↦ WedgeAt.inl '' LX n ∪ WedgeAt.inr '' LY n,
      fun n ↦ wedgeAt_glue_separator hx₀ hy₀ (hAB n).2.2 (hLX n) (hLY n), ?_⟩
    ext z
    simp only [mem_iInter, mem_union, mem_image, mem_empty_iff_false, iff_false, not_forall]
    cases z with
    | glue =>
      obtain ⟨_, UX, VX, _, _, _, hAUX, hBVX, hUVLX⟩ := hLX 0
      obtain ⟨_, UY, VY, _, _, _, hAUY, hBVY, hUVLY⟩ := hLY 0
      refine ⟨0, ?_⟩
      rintro (⟨x, hx, hEq⟩ | ⟨y, hy, hEq⟩)
      · have hxx₀ : x = x₀ := WedgeAt.inl_injective (hEq.trans WedgeAt.inl_base.symm)
        subst hxx₀
        by_cases hB : WedgeAt.glue ∈ B 0
        · have : x₀ ∈ UX ∪ VX :=
            Or.inr (hBVX (by change WedgeAt.inl x₀ ∈ B 0; rwa [WedgeAt.inl_base]))
          rw [hUVLX] at this; exact this hx
        · have : x₀ ∈ UX ∪ VX := Or.inl (hAUX (by simp [AX, hB]))
          rw [hUVLX] at this; exact this hx
      · have hyy₀ : y = y₀ := WedgeAt.inr_injective (hEq.trans WedgeAt.inr_base.symm)
        subst hyy₀
        by_cases hB : WedgeAt.glue ∈ B 0
        · have : y₀ ∈ UY ∪ VY :=
            Or.inr (hBVY (by change WedgeAt.inr y₀ ∈ B 0; rwa [WedgeAt.inr_base]))
          rw [hUVLY] at this; exact this hy
        · have : y₀ ∈ UY ∪ VY := Or.inl (hAUY (by simp [AY, hB]))
          rw [hUVLY] at this; exact this hy
    | left x =>
      have hnot : x.val ∉ ⋂ n, LX n := by rw [hLXe]; exact notMem_empty x.val
      simp only [mem_iInter, not_forall] at hnot
      obtain ⟨n, hn⟩ := hnot
      refine ⟨n, ?_⟩
      rintro (⟨a, ha, hEq⟩ | ⟨b, _, hEq⟩)
      · exact hn (WedgeAt.inl_injective (hEq.trans (WedgeAt.inl_of_ne x.property).symm) ▸ ha)
      · exact x.property
          (WedgeAt.inl_eq_inr_iff.1 ((WedgeAt.inl_of_ne x.property).trans hEq.symm)).1
    | right y =>
      have hnot : y.val ∉ ⋂ n, LY n := by rw [hLYe]; exact notMem_empty y.val
      simp only [mem_iInter, not_forall] at hnot
      obtain ⟨n, hn⟩ := hnot
      refine ⟨n, ?_⟩
      rintro (⟨a, _, hEq⟩ | ⟨b, hb, hEq⟩)
      · exact y.property
          (WedgeAt.inl_eq_inr_iff.1 (hEq.trans (WedgeAt.inr_of_ne y.property).symm)).2
      · exact hn (WedgeAt.inr_injective (hEq.trans (WedgeAt.inr_of_ne y.property).symm) ▸ hb)

/-- If a closed-point wedge embeds in `ℝ`, its left summand embeds in `ℝ`. -/
theorem wedge_embeddableInRealLine_left [hX : HasClosedPoint X] [hY : HasClosedPoint Y]
    [EmbeddableInRealLine (ClosedPointWedge X Y)] : EmbeddableInRealLine X := by
  have hW : EmbeddableInRealLine (WedgeAt X Y
      (ClosedPointWedge.canonicalBasepoint hX) (ClosedPointWedge.canonicalBasepoint hY)) :=
    (Homeomorph.embeddableInRealLine_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).1
      inferInstance
  obtain ⟨f, hf⟩ := hW.out
  exact ⟨f ∘ WedgeAt.inl, hf.comp (WedgeAt.isClosedEmbedding_inl
    (ClosedPointWedge.isClosed_canonicalBasepoint hY)).isEmbedding⟩

/-- If a closed-point wedge embeds in `ℝ`, its right summand embeds in `ℝ`. -/
theorem wedge_embeddableInRealLine_right [hX : HasClosedPoint X] [hY : HasClosedPoint Y]
    [EmbeddableInRealLine (ClosedPointWedge X Y)] : EmbeddableInRealLine Y := by
  have hW : EmbeddableInRealLine (WedgeAt X Y
      (ClosedPointWedge.canonicalBasepoint hX) (ClosedPointWedge.canonicalBasepoint hY)) :=
    (Homeomorph.embeddableInRealLine_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).1
      inferInstance
  obtain ⟨f, hf⟩ := hW.out
  exact ⟨f ∘ WedgeAt.inr, hf.comp (WedgeAt.isClosedEmbedding_inr
    (ClosedPointWedge.isClosed_canonicalBasepoint hX)).isEmbedding⟩

/-- A closed-point wedge of a nontrivial locally compact space and a nowhere locally compact
space is not homogeneous. -/
theorem wedge_not_homogeneous_of_locallyCompact_nowhereLocallyCompact
    [hX : HasClosedPoint X] [hY : HasClosedPoint Y]
    [Nontrivial X] [LocallyCompactSpace X] [NowhereLocallyCompactSpace Y] :
    ¬HomogeneousSpace (ClosedPointWedge X Y) := by
  intro hhom
  have hhom' : HomogeneousSpace (WedgeAt X Y
      (ClosedPointWedge.canonicalBasepoint hX) (ClosedPointWedge.canonicalBasepoint hY)) :=
    (Homeomorph.homogeneousSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).1 hhom
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  have hx₀ := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hy₀ := ClosedPointWedge.isClosed_canonicalBasepoint hY
  obtain ⟨x, hxne⟩ := exists_ne x₀
  obtain ⟨K, hKn, hKsub, hKc⟩ := LocallyCompactSpace.local_compact_nhds x {x₀}ᶜ
    (hx₀.isOpen_compl.mem_nhds hxne)
  obtain ⟨U, hUK, hUo, hxU⟩ := mem_nhds_iff.1 hKn
  have hUo' : IsOpen (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' U) :=
    WedgeAt.isOpen_image_inl_of_notMem hUo (fun h ↦ hKsub (hUK h) rfl)
  have hKn' : WedgeAt.inl (x₀ := x₀) (y₀ := y₀) '' K ∈ 𝓝 (WedgeAt.inl (x₀ := x₀) (y₀ := y₀) x) :=
    mem_nhds_iff.2 ⟨WedgeAt.inl '' U, image_mono hUK, hUo', ⟨x, hxU, rfl⟩⟩
  obtain ⟨h, hh⟩ := hhom'.out (WedgeAt.inl x) WedgeAt.glue
  have hKglue_n : h '' (WedgeAt.inl '' K) ∈ 𝓝 (WedgeAt.glue : WedgeAt X Y x₀ y₀) := by
    rw [← hh]
    exact h.isOpenMap.image_mem_nhds hKn'
  have hKglue_c : IsCompact (h '' (WedgeAt.inl '' K)) :=
    (hKc.image WedgeAt.continuous_inl).image h.continuous
  have hclR := WedgeAt.isClosedEmbedding_inr (Y := Y) (y₀ := y₀) hx₀
  exact (nowhereLocallyCompactSpace_iff_no_compact_nhds.1 inferInstance) y₀
    ⟨WedgeAt.inr ⁻¹' (h '' (WedgeAt.inl '' K)),
      WedgeAt.continuous_inr.continuousAt.preimage_mem_nhds
        (by rw [WedgeAt.inr_base]; exact hKglue_n),
      hclR.isCompact_preimage hKglue_c⟩

/-- Swapped-summand local-compactness mismatch non-homogeneity for `ClosedPointWedge`. -/
theorem wedge_not_homogeneous_of_nowhereLocallyCompact_locallyCompact
    [hX : HasClosedPoint X] [hY : HasClosedPoint Y]
    [NowhereLocallyCompactSpace X] [Nontrivial Y] [LocallyCompactSpace Y] :
    ¬HomogeneousSpace (ClosedPointWedge X Y) := by
  intro hhom
  have hhom' : HomogeneousSpace (ClosedPointWedge Y X) :=
    (Homeomorph.homogeneousSpace_iff
      ((ClosedPointWedge.equivWedgeAt (X := X) (Y := Y)).trans
        (WedgeAt.swapHomeomorph.trans (ClosedPointWedge.equivWedgeAt (X := Y) (Y := X)).symm))).1
      hhom
  exact wedge_not_homogeneous_of_locallyCompact_nowhereLocallyCompact (X := Y) (Y := X) hhom'

/-- A closed-point wedge of a nontrivial totally disconnected space and a nontrivial connected
space is not homogeneous. -/
theorem wedge_not_homogeneous_of_totallyDisconnected_connected
    [hX : HasClosedPoint X] [hY : HasClosedPoint Y]
    [Nontrivial X] [TotallyDisconnectedSpace X] [PreconnectedSpace Y] [Nontrivial Y] :
    ¬HomogeneousSpace (ClosedPointWedge X Y) := by
  intro hhom
  have hhom' : HomogeneousSpace (WedgeAt X Y
      (ClosedPointWedge.canonicalBasepoint hX) (ClosedPointWedge.canonicalBasepoint hY)) :=
    (Homeomorph.homogeneousSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := Y))).1 hhom
  let x₀ := ClosedPointWedge.canonicalBasepoint hX
  let y₀ := ClosedPointWedge.canonicalBasepoint hY
  obtain ⟨x, hxne⟩ := exists_ne x₀
  obtain ⟨y, hyne⟩ := exists_ne y₀
  obtain ⟨h, hh⟩ := hhom'.out WedgeAt.glue (WedgeAt.left ⟨x, hxne⟩)
  have hconn : IsPreconnected (h '' range (WedgeAt.inr (x₀ := x₀) (y₀ := y₀))) :=
    (isPreconnected_range WedgeAt.continuous_inr).image h h.continuous.continuousOn
  have hproj : IsPreconnected
      (WedgeAt.retractLeft '' (h '' range (WedgeAt.inr (x₀ := x₀) (y₀ := y₀)))) :=
    hconn.image _ WedgeAt.continuous_retractLeft.continuousOn
  have hss := TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hproj
  have hmem1 : x ∈ WedgeAt.retractLeft '' (h '' range (WedgeAt.inr (x₀ := x₀) (y₀ := y₀))) :=
    ⟨WedgeAt.left ⟨x, hxne⟩, ⟨WedgeAt.glue, ⟨y₀, WedgeAt.inr_base⟩, hh⟩, rfl⟩
  have hmem2 : WedgeAt.retractLeft (h (WedgeAt.inr y)) ∈
      WedgeAt.retractLeft '' (h '' range (WedgeAt.inr (x₀ := x₀) (y₀ := y₀))) :=
    ⟨h (WedgeAt.inr y), ⟨WedgeAt.inr y, ⟨y, rfl⟩, rfl⟩, rfl⟩
  have hEq : WedgeAt.retractLeft (h (WedgeAt.inr y)) = x := hss hmem2 hmem1
  cases hhy : h (WedgeAt.inr y) with
  | glue =>
    rw [hhy] at hEq
    exact hxne hEq.symm
  | left a =>
    rw [hhy] at hEq
    have ha : a = ⟨x, hxne⟩ := Subtype.ext hEq
    have hEq2 : h (WedgeAt.inr y) = h WedgeAt.glue := by rw [hhy, ha, hh]
    exact hyne (WedgeAt.inr_injective ((h.injective hEq2).trans WedgeAt.inr_base.symm))
  | right b =>
    rw [hhy] at hEq
    exact hxne hEq.symm

/-- Swapped-summand connectedness mismatch non-homogeneity for `ClosedPointWedge`. -/
theorem wedge_not_homogeneous_of_connected_totallyDisconnected
    [hX : HasClosedPoint X] [hY : HasClosedPoint Y]
    [PreconnectedSpace X] [Nontrivial X] [Nontrivial Y] [TotallyDisconnectedSpace Y] :
    ¬HomogeneousSpace (ClosedPointWedge X Y) := by
  intro hhom
  have hhom' : HomogeneousSpace (ClosedPointWedge Y X) :=
    (Homeomorph.homogeneousSpace_iff
      ((ClosedPointWedge.equivWedgeAt (X := X) (Y := Y)).trans
        (WedgeAt.swapHomeomorph.trans (ClosedPointWedge.equivWedgeAt (X := Y) (Y := X)).symm))).1
      hhom
  exact wedge_not_homogeneous_of_totallyDisconnected_connected (X := Y) (Y := X) hhom'

/-- The closed-point self-wedge of a nontrivial space with a closed point is not rigid. -/
theorem wedge_self_not_rigid [hX : HasClosedPoint X] [Nontrivial X] :
    ¬RigidSpace (ClosedPointWedge X X) := by
  intro hrig
  have hrig' : RigidSpace (WedgeAt X X
      (ClosedPointWedge.canonicalBasepoint hX) (ClosedPointWedge.canonicalBasepoint hX)) :=
    (Homeomorph.rigidSpace_iff (ClosedPointWedge.equivWedgeAt (X := X) (Y := X))).1 hrig
  obtain ⟨x, hxne⟩ := exists_ne (ClosedPointWedge.canonicalBasepoint hX)
  have hid := hrig'.out WedgeAt.swapHomeomorph
  have hpt := congrArg (fun f : WedgeAt X X _ _ ≃ₜ WedgeAt X X _ _ ↦ f (WedgeAt.left ⟨x, hxne⟩)) hid
  cases hpt

end WedgeTransfers

/-! ### Section 2: One-point compactification (`OnePoint X`) -/

section OnePointTransfers

variable {X : Type u} [TopologicalSpace X]

/-- In a regular space, every open neighbourhood of `x` contains an open neighbourhood whose
closure lies inside it. -/
private theorem exists_open_closure_subset_of_regular [RegularSpace X] {x : X} {U : Set X}
    (hUo : IsOpen U) (hxU : x ∈ U) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ⊆ U := by
  obtain ⟨K, hKn, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU)
  exact ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.2 hKn,
    (closure_minimal interior_subset hKc).trans hKU⟩

/-- If `X` is Hausdorff, weakly locally compact, and has covering dimension at most `n`, then
`OnePoint X` has covering dimension at most `n`. -/
theorem onePoint_coveringDimLe [T2Space X] [WeaklyLocallyCompactSpace X] {n : ℕ}
    (hX : CoveringDimLe X n) : CoveringDimLe (OnePoint X) n := by
  classical
  have _ : T2Space (OnePoint X) := inferInstance
  have _ : CompactSpace (OnePoint X) := inferInstance
  have _ : RegularSpace (OnePoint X) := inferInstance
  intro m U hUo hUcov
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hUcov ▸ mem_univ (∞ : OnePoint X))
  obtain ⟨W, hWo, hinfW, hclW⟩ := exists_open_closure_subset_of_regular (hUo i₀) hi₀
  let UX : Fin m → Set X := fun i ↦
    if i = i₀ then ((↑) : X → OnePoint X) ⁻¹' U i
    else (((↑) : X → OnePoint X) ⁻¹' U i) ∩ ((↑) : X → OnePoint X) ⁻¹' (closure W)ᶜ
  have hUXo : ∀ i, IsOpen (UX i) := fun i ↦ by
    by_cases h : i = i₀
    · subst h; simp only [UX, ↓reduceIte]; exact (hUo i).preimage OnePoint.continuous_coe
    · simp only [UX, h, ↓reduceIte]
      exact ((hUo i).preimage OnePoint.continuous_coe).inter
        (isClosed_closure.isOpen_compl.preimage OnePoint.continuous_coe)
  have hUXcov : (⋃ i, UX i) = univ := eq_univ_of_forall fun x ↦ by
    by_cases hxcl : (x : OnePoint X) ∈ closure W
    · exact mem_iUnion.2 ⟨i₀, by simp [UX, hclW hxcl]⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUcov ▸ mem_univ (x : OnePoint X))
      refine mem_iUnion.2 ⟨i, ?_⟩
      by_cases h : i = i₀
      · subst h; simpa [UX] using hi
      · simp [UX, h, hi, hxcl]
  obtain ⟨VX, hVXo, hVXU, hVXcov, hVXord⟩ := hX m UX hUXo hUXcov
  let V : Fin m → Set (OnePoint X) := fun i ↦
    if i = i₀ then ((↑) '' VX i) ∪ W else (↑) '' VX i
  refine ⟨V, fun i ↦ ?_, ?_, ?_, ?_⟩
  · by_cases h : i = i₀
    · subst h; simp only [V, ↓reduceIte]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ (hVXo i)).union hWo
    · simp only [V, h, ↓reduceIte]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (hVXo i)
  · intro i z hz
    by_cases h : i = i₀
    · subst h
      simp only [V, ↓reduceIte] at hz
      rcases hz with ⟨x, hx, rfl⟩ | hzW
      · have := hVXU i hx
        simpa [UX] using this
      · exact hclW (subset_closure hzW)
    · simp only [V, h, ↓reduceIte] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hmem := hVXU i hx
      simp only [UX, h, ↓reduceIte] at hmem
      exact hmem.1
  · refine eq_univ_of_forall fun z ↦ ?_
    induction z using OnePoint.rec with
    | infty => exact mem_iUnion.2 ⟨i₀, by simp [V, hinfW]⟩
    | coe x =>
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hVXcov ▸ mem_univ x)
      refine mem_iUnion.2 ⟨i, ?_⟩
      by_cases h : i = i₀
      · subst h; simp only [V, ↓reduceIte]; exact Or.inl ⟨x, hi, rfl⟩
      · simp only [V, h, ↓reduceIte]; exact ⟨x, hi, rfl⟩
  · intro z
    induction z using OnePoint.rec with
    | infty =>
      have hsub : {i : Fin m | (∞ : OnePoint X) ∈ V i} ⊆ {i₀} := by
        intro i hi
        by_contra hne
        rw [mem_singleton_iff] at hne
        have hi' : (∞ : OnePoint X) ∈ ((↑) : X → OnePoint X) '' VX i := by
          simp only [mem_ofPred_eq, V, hne, ↓reduceIte] at hi
          exact hi
        obtain ⟨x, _, hEq⟩ := hi'
        exact OnePoint.coe_ne_infty x hEq
      exact (ncard_le_ncard hsub (toFinite _)).trans (by simp)
    | coe x =>
      by_cases hxW : (x : OnePoint X) ∈ W
      · have hsub : {i : Fin m | (x : OnePoint X) ∈ V i} ⊆ {i₀} := by
          intro i hi
          by_contra hne
          rw [mem_singleton_iff] at hne
          have hi' : (x : OnePoint X) ∈ ((↑) : X → OnePoint X) '' VX i := by
            simpa [V, hne] using hi
          obtain ⟨x', hx', hEq⟩ := hi'
          have hxx' : x' = x := OnePoint.coe_injective hEq
          subst hxx'
          have hmem := hVXU i hx'
          simp only [UX, hne, ↓reduceIte] at hmem
          exact hmem.2 (subset_closure hxW)
        exact (ncard_le_ncard hsub (toFinite _)).trans (by simp)
      · have heq : {i : Fin m | (x : OnePoint X) ∈ V i} = {i : Fin m | x ∈ VX i} := by
          ext i
          by_cases h : i = i₀
          · simp [V, h, hxW, OnePoint.coe_injective.eq_iff]
          · simp [V, h, OnePoint.coe_injective.eq_iff]
        rw [heq]
        exact hVXord x

/-- The one-point compactification of a Hausdorff weakly locally compact space of dimension at most
one has dimension at most one. -/
theorem onePoint_dimAtMostOne [T2Space X] [WeaklyLocallyCompactSpace X] [DimAtMostOneSpace X] :
    DimAtMostOneSpace (OnePoint X) :=
  ⟨onePoint_coveringDimLe DimAtMostOneSpace.out⟩

/-- The one-point compactification of a Hausdorff weakly locally compact finite-dimensional space is
finite-dimensional. -/
theorem onePoint_finiteDimensional [T2Space X] [WeaklyLocallyCompactSpace X]
    [FiniteDimensionalSpace X] : FiniteDimensionalSpace (OnePoint X) :=
  let ⟨n, hn⟩ := FiniteDimensionalSpace.out (X := X)
  ⟨n, onePoint_coveringDimLe hn⟩

/-- The one-point compactification of a Hausdorff weakly locally compact weakly
infinite-dimensional space is weakly infinite-dimensional. -/
theorem onePoint_weaklyInfiniteDimensional [T2Space X] [WeaklyLocallyCompactSpace X]
    [WeaklyInfiniteDimensionalSpace X] : WeaklyInfiniteDimensionalSpace (OnePoint X) := by
  classical
  have _ : T2Space (OnePoint X) := inferInstance
  have _ : CompactSpace (OnePoint X) := inferInstance
  have _ : RegularSpace (OnePoint X) := inferInstance
  refine ⟨fun A B hAB ↦ ?_⟩
  have hW_ex : ∀ n, ∃ W : Set (OnePoint X), IsOpen W ∧ (∞ : OnePoint X) ∈ W ∧
      (if (∞ : OnePoint X) ∈ B n then Disjoint (closure W) (A n)
       else Disjoint (closure W) (B n)) := fun n ↦ by
    by_cases hB : (∞ : OnePoint X) ∈ B n
    · have hnotA : (∞ : OnePoint X) ∉ A n := fun hA ↦ Set.disjoint_left.1 (hAB n).2.2 hA hB
      obtain ⟨W, hWo, hinfW, hclW⟩ :=
        exists_open_closure_subset_of_regular (hAB n).1.isOpen_compl hnotA
      refine ⟨W, hWo, hinfW, ?_⟩
      simp only [hB, ↓reduceIte]
      exact Set.disjoint_left.2 fun _ hx hA ↦ hclW hx hA
    · obtain ⟨W, hWo, hinfW, hclW⟩ :=
        exists_open_closure_subset_of_regular (hAB n).2.1.isOpen_compl hB
      refine ⟨W, hWo, hinfW, ?_⟩
      simp only [hB, ↓reduceIte]
      exact Set.disjoint_left.2 fun _ hx hBn ↦ hclW hx hBn
  choose W hWo hinfW hWdisj using hW_ex
  let AX : ℕ → Set X := fun n ↦
    if (∞ : OnePoint X) ∈ B n then ((↑) : X → OnePoint X) ⁻¹' A n
    else ((↑) : X → OnePoint X) ⁻¹' (A n ∪ closure (W n))
  let BX : ℕ → Set X := fun n ↦
    if (∞ : OnePoint X) ∈ B n then ((↑) : X → OnePoint X) ⁻¹' (B n ∪ closure (W n))
    else ((↑) : X → OnePoint X) ⁻¹' B n
  have hABX : ∀ n, IsClosed (AX n) ∧ IsClosed (BX n) ∧ Disjoint (AX n) (BX n) := fun n ↦ by
    have hdisW := hWdisj n
    by_cases hB : (∞ : OnePoint X) ∈ B n
    · simp only [AX, BX, hB, ↓reduceIte] at hdisW ⊢
      exact ⟨(hAB n).1.preimage OnePoint.continuous_coe,
        ((hAB n).2.1.union isClosed_closure).preimage OnePoint.continuous_coe,
        ((hAB n).2.2.union_right hdisW.symm).preimage _⟩
    · simp only [AX, BX, hB, ↓reduceIte] at hdisW ⊢
      exact ⟨((hAB n).1.union isClosed_closure).preimage OnePoint.continuous_coe,
        (hAB n).2.1.preimage OnePoint.continuous_coe,
        ((hAB n).2.2.union_left hdisW).preimage _⟩
  obtain ⟨LX, hLX, hLXe⟩ := WeaklyInfiniteDimensionalSpace.out AX BX hABX
  refine ⟨fun n ↦ (↑) '' LX n, fun n ↦ ?_, ?_⟩
  · obtain ⟨hLXc, UX, VX, hUXo, hVXo, hUVX, hAUX, hBVX, hUVLX⟩ := hLX n
    let U : Set (OnePoint X) :=
      if (∞ : OnePoint X) ∈ B n then (↑) '' UX else ((↑) '' UX) ∪ W n
    let V : Set (OnePoint X) :=
      if (∞ : OnePoint X) ∈ B n then ((↑) '' VX) ∪ W n else (↑) '' VX
    have hUo : IsOpen U := by
      by_cases hB : (∞ : OnePoint X) ∈ B n
      · simp only [U, hB, ↓reduceIte]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hUXo
      · simp only [U, hB, ↓reduceIte]
        exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ hUXo).union (hWo n)
    have hVo : IsOpen V := by
      by_cases hB : (∞ : OnePoint X) ∈ B n
      · simp only [V, hB, ↓reduceIte]
        exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ hVXo).union (hWo n)
      · simp only [V, hB, ↓reduceIte]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hVXo
    have hUV : Disjoint U V := by
      refine Set.disjoint_left.2 fun z hzU hzV ↦ ?_
      by_cases hB : (∞ : OnePoint X) ∈ B n
      · simp only [U, V, hB, ↓reduceIte] at hzU hzV
        obtain ⟨x, hxU, rfl⟩ := hzU
        rcases hzV with ⟨x', hx'V, hEq⟩ | hxW
        · exact Set.disjoint_left.1 hUVX hxU (OnePoint.coe_injective hEq ▸ hx'V)
        · have hxB : x ∈ BX n := by simp [BX, hB, subset_closure hxW]
          exact Set.disjoint_left.1 hUVX hxU (hBVX hxB)
      · simp only [U, V, hB, ↓reduceIte] at hzU hzV
        obtain ⟨x, hxV, rfl⟩ := hzV
        rcases hzU with ⟨x', hx'U, hEq⟩ | hxW
        · exact Set.disjoint_left.1 hUVX (OnePoint.coe_injective hEq ▸ hx'U) hxV
        · have hxA : x ∈ AX n := by simp [AX, hB, subset_closure hxW]
          exact Set.disjoint_left.1 hUVX (hAUX hxA) hxV
    have hUVL : U ∪ V = (((↑) : X → OnePoint X) '' LX n)ᶜ := by
      ext z
      induction z using OnePoint.rec with
      | infty =>
        have hnotL : (∞ : OnePoint X) ∉ (↑) '' LX n := by
          rintro ⟨x, _, hEq⟩; exact OnePoint.coe_ne_infty x hEq
        have hmemUV : (∞ : OnePoint X) ∈ U ∪ V := by
          by_cases hB : (∞ : OnePoint X) ∈ B n
          · exact Or.inr (by simp [V, hB, hinfW n])
          · exact Or.inl (by simp [U, hB, hinfW n])
        simp [hnotL, hmemUV]
      | coe x =>
        have hmemX : x ∈ UX ∪ VX ↔ x ∉ LX n := by
          simpa only [mem_compl_iff] using Set.ext_iff.1 hUVLX x
        have hWsub : (x : OnePoint X) ∈ W n → x ∈ UX ∪ VX := fun hxW ↦ by
          by_cases hB : (∞ : OnePoint X) ∈ B n
          · exact Or.inr (hBVX (by simp [BX, hB, subset_closure hxW]))
          · exact Or.inl (hAUX (by simp [AX, hB, subset_closure hxW]))
        by_cases hB : (∞ : OnePoint X) ∈ B n
        · simp only [U, V, hB, ↓reduceIte, mem_union, mem_compl_iff,
            OnePoint.coe_injective.mem_set_image]
          constructor
          · rintro (hxU | (hxV | hxW))
            · exact hmemX.1 (Or.inl hxU)
            · exact hmemX.1 (Or.inr hxV)
            · exact hmemX.1 (hWsub hxW)
          · intro hxL
            rcases hmemX.2 hxL with hxU | hxV
            · exact Or.inl hxU
            · exact Or.inr (Or.inl hxV)
        · simp only [U, V, hB, ↓reduceIte, mem_union, mem_compl_iff,
            OnePoint.coe_injective.mem_set_image]
          constructor
          · rintro ((hxU | hxW) | hxV)
            · exact hmemX.1 (Or.inl hxU)
            · exact hmemX.1 (hWsub hxW)
            · exact hmemX.1 (Or.inr hxV)
          · intro hxL
            rcases hmemX.2 hxL with hxU | hxV
            · exact Or.inl (Or.inl hxU)
            · exact Or.inr hxV
    have hLc : IsClosed (((↑) : X → OnePoint X) '' LX n) := by
      rw [← isOpen_compl_iff, ← hUVL]
      exact hUo.union hVo
    refine ⟨hLc, U, V, hUo, hVo, hUV, ?_, ?_, hUVL⟩
    · intro z hzA
      induction z using OnePoint.rec with
      | infty =>
        have hnotB : (∞ : OnePoint X) ∉ B n := Set.disjoint_left.1 (hAB n).2.2 hzA
        simp [U, hnotB, hinfW n]
      | coe x =>
        by_cases hB : (∞ : OnePoint X) ∈ B n
        · simp only [U, hB, ↓reduceIte]
          exact ⟨x, hAUX (by simp [AX, hB, hzA]), rfl⟩
        · simp only [U, hB, ↓reduceIte]
          exact Or.inl ⟨x, hAUX (by simp [AX, hB, hzA]), rfl⟩
    · intro z hzB
      induction z using OnePoint.rec with
      | infty => simp [V, hzB, hinfW n]
      | coe x =>
        by_cases hB : (∞ : OnePoint X) ∈ B n
        · simp only [V, hB, ↓reduceIte]
          exact Or.inl ⟨x, hBVX (by simp [BX, hB, hzB]), rfl⟩
        · simp only [V, hB, ↓reduceIte]
          exact ⟨x, hBVX (by simp [BX, hB, hzB]), rfl⟩
  · ext z
    simp only [mem_iInter, mem_image, mem_empty_iff_false, iff_false, not_forall]
    induction z using OnePoint.rec with
    | infty => exact ⟨0, fun ⟨x, _, hEq⟩ ↦ OnePoint.coe_ne_infty x hEq⟩
    | coe x =>
      have hnot : x ∉ ⋂ n, LX n := by rw [hLXe]; exact notMem_empty x
      simp only [mem_iInter, not_forall] at hnot
      obtain ⟨n, hn⟩ := hnot
      exact ⟨n, fun ⟨x', hx', hEq⟩ ↦ hn (OnePoint.coe_injective hEq ▸ hx')⟩

/-- The one-point compactification is countable-dimensional iff `X` is. -/
theorem onePoint_countableDimensional_iff :
    CountableDimensionalSpace (OnePoint X) ↔ CountableDimensionalSpace X :=
  ⟨fun _ ↦ countableDimensionalSpace_of_isEmbedding OnePoint.isOpenEmbedding_coe.isEmbedding,
   fun _ ↦ onePoint_countableDimensional⟩

/-- If `OnePoint X` is punctiform, then `X` is punctiform. -/
theorem onePoint_punctiform_of_onePoint [PunctiformSpace (OnePoint X)] : PunctiformSpace X := by
  refine ⟨fun K hKc hKconn a ha b hb ↦ ?_⟩
  have hsub := PunctiformSpace.out (((↑) : X → OnePoint X) '' K)
    (hKc.image OnePoint.continuous_coe) (hKconn.image _ OnePoint.continuous_coe.continuousOn)
  exact OnePoint.coe_injective (hsub ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)

/-- If `OnePoint X` embeds in `ℝ`, then `X` embeds in `ℝ`. -/
theorem onePoint_embeddableInRealLine_of_onePoint [EmbeddableInRealLine (OnePoint X)] :
    EmbeddableInRealLine X :=
  let ⟨f, hf⟩ := EmbeddableInRealLine.out (X := OnePoint X)
  ⟨f ∘ ((↑) : X → OnePoint X), hf.comp OnePoint.isOpenEmbedding_coe.isEmbedding⟩

end OnePointTransfers

/-! ### Section 3: Countable power (`ℕ → X`) -/

section PiNatTransfers

variable {X : Type u} [TopologicalSpace X]

/-- A countable power `ℕ → X` is contractible iff `X` is contractible. -/
theorem piNat_contractible_iff : ContractibleSpace (ℕ → X) ↔ ContractibleSpace X :=
  ⟨fun _ ↦ contractible_of_retract
      ⟨fun x _ ↦ x, continuous_pi fun _ ↦ continuous_id⟩
      ⟨fun f ↦ f 0, continuous_apply 0⟩ (fun _ ↦ rfl),
   fun _ ↦ piNat_contractible⟩

/-- A countable power `ℕ → X` is punctiform iff `X` is punctiform. -/
theorem piNat_punctiform_iff : PunctiformSpace (ℕ → X) ↔ PunctiformSpace X := by
  refine ⟨fun _ ↦ ⟨fun K hKc hKconn a ha b hb ↦ ?_⟩, fun _ ↦ piNat_punctiform⟩
  have hsub := PunctiformSpace.out ((fun x : X ↦ fun _ : ℕ ↦ x) '' K)
    (hKc.image isEmbedding_const_pi_nat.continuous)
    (hKconn.image _ isEmbedding_const_pi_nat.continuous.continuousOn)
  exact congrFun (hsub ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩) 0

/-- Covering dimension passes from `ℕ → X` down to `X` (via the constant-sequence retraction). -/
theorem piNat_coveringDimLe_of_piNat {n : ℕ} (h : CoveringDimLe (ℕ → X) n) : CoveringDimLe X n := by
  intro m U hUo hUcov
  obtain ⟨V, hVo, hVU, hVcov, hVord⟩ := h m (fun i ↦ (fun f : ℕ → X ↦ f 0) ⁻¹' U i)
    (fun i ↦ (hUo i).preimage (continuous_apply 0))
    (by rw [← preimage_iUnion, hUcov, preimage_univ])
  let diag : X → (ℕ → X) := fun x _ ↦ x
  have hdiag : Continuous diag := continuous_pi fun _ ↦ continuous_id
  refine ⟨fun i ↦ diag ⁻¹' V i, fun i ↦ (hVo i).preimage hdiag, fun i x hx ↦ hVU i hx,
    by rw [← preimage_iUnion, hVcov, preimage_univ], fun x ↦ hVord (diag x)⟩

/-- If `ℕ → X` has dimension at most one, then `X` has dimension at most one. -/
theorem piNat_dimAtMostOne_of_piNat [DimAtMostOneSpace (ℕ → X)] : DimAtMostOneSpace X :=
  ⟨piNat_coveringDimLe_of_piNat DimAtMostOneSpace.out⟩

/-- If `ℕ → X` is finite-dimensional, then `X` is finite-dimensional. -/
theorem piNat_finiteDimensional_of_piNat [FiniteDimensionalSpace (ℕ → X)] :
    FiniteDimensionalSpace X :=
  let ⟨n, hn⟩ := FiniteDimensionalSpace.out (X := ℕ → X)
  ⟨n, piNat_coveringDimLe_of_piNat hn⟩

/-- If `ℕ → X` is countable-dimensional, then `X` is countable-dimensional. -/
theorem piNat_countableDimensional_of_piNat [CountableDimensionalSpace (ℕ → X)] :
    CountableDimensionalSpace X :=
  countableDimensionalSpace_of_isEmbedding isEmbedding_const_pi_nat

/-- If `ℕ → X` is weakly infinite-dimensional, then `X` is weakly infinite-dimensional. -/
theorem piNat_weaklyInfiniteDimensional_of_piNat [WeaklyInfiniteDimensionalSpace (ℕ → X)] :
    WeaklyInfiniteDimensionalSpace X := by
  refine ⟨fun A B hAB ↦ ?_⟩
  let e0 : (ℕ → X) → X := fun f ↦ f 0
  have he0 : Continuous e0 := continuous_apply 0
  let diag : X → (ℕ → X) := fun x _ ↦ x
  have hdiag : Continuous diag := continuous_pi fun _ ↦ continuous_id
  have hAB' : ∀ n, IsClosed (e0 ⁻¹' A n) ∧ IsClosed (e0 ⁻¹' B n) ∧
      Disjoint (e0 ⁻¹' A n) (e0 ⁻¹' B n) := fun n ↦
    ⟨(hAB n).1.preimage he0, (hAB n).2.1.preimage he0, (hAB n).2.2.preimage e0⟩
  obtain ⟨L, hL, hLe⟩ := WeaklyInfiniteDimensionalSpace.out _ _ hAB'
  refine ⟨fun n ↦ diag ⁻¹' L n, fun n ↦ ?_, by rw [← preimage_iInter, hLe]; rfl⟩
  obtain ⟨hLc, U, V, hUo, hVo, hUV, hAU, hBV, hUVL⟩ := hL n
  refine ⟨hLc.preimage hdiag, diag ⁻¹' U, diag ⁻¹' V, hUo.preimage hdiag, hVo.preimage hdiag,
    hUV.preimage diag, fun x hx ↦ hAU hx, fun x hx ↦ hBV hx, ?_⟩
  rw [← preimage_union, hUVL, preimage_compl]

/-- If `ℕ → X` embeds in `ℝ`, then `X` embeds in `ℝ`. -/
theorem piNat_embeddableInRealLine_of_piNat [EmbeddableInRealLine (ℕ → X)] :
    EmbeddableInRealLine X :=
  let ⟨f, hf⟩ := EmbeddableInRealLine.out (X := ℕ → X)
  ⟨f ∘ (fun x : X ↦ fun _ : ℕ ↦ x), hf.comp isEmbedding_const_pi_nat⟩

/-- If `ℕ → X` has a countable dispersion set, then `X` has a countable dispersion set. -/
theorem piNat_hasCountableDispersionSet_of_piNat [HasCountableDispersionSet (ℕ → X)] :
    HasCountableDispersionSet X := by
  obtain ⟨D, hDc, hDt⟩ := HasCountableDispersionSet.exists_set (X := ℕ → X)
  let diag : X → (ℕ → X) := fun x _ ↦ x
  refine ⟨diag ⁻¹' D, hDc.preimage isEmbedding_const_pi_nat.injective, ?_⟩
  intro s hs hsc a ha b hb
  have himg : diag '' s ⊆ Dᶜ := by rintro _ ⟨x, hx, rfl⟩; exact hs hx
  exact isEmbedding_const_pi_nat.injective
    (hDt _ himg (hsc.image _ isEmbedding_const_pi_nat.continuous.continuousOn)
      ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)

/-- A Hausdorff space that is not totally path-disconnected admits a closed embedding of the
Hilbert cube into its countable power `ℕ → X`. -/
private theorem exists_closedEmbedding_hilbertCube_piNat [T2Space X]
    (h : ¬TotallyPathDisconnectedSpace X) :
    ∃ φ : (ℕ → unitInterval) → (ℕ → X), IsClosedEmbedding φ := by
  have hex : ∃ (x y : X), x ≠ y ∧ Joined x y := by
    by_contra hall
    push Not at hall
    exact h ⟨fun x y hxy ↦ by_contra fun hne ↦ hall x y hne hxy⟩
  obtain ⟨x, y, hxy, ⟨p⟩⟩ := hex
  obtain ⟨r, hr_inj, -⟩ := PathLoopErasure.path_contains_injective p hxy
  let φ : (ℕ → unitInterval) → (ℕ → X) := fun f n ↦ r (f n)
  have hφ_cont : Continuous φ := continuous_pi fun n ↦ r.continuous.comp (continuous_apply n)
  have hφ_inj : Injective φ := fun f g hfg ↦ funext fun n ↦ hr_inj (congrFun hfg n)
  exact ⟨φ, hφ_cont.isClosedEmbedding hφ_inj⟩

/-- If `X` is Hausdorff and not totally path-disconnected, then `ℕ → X` is not weakly
infinite-dimensional (the Hilbert cube embeds as a closed subspace). -/
theorem piNat_not_weaklyInfiniteDimensional_of_not_totallyPathDisconnected [T2Space X]
    (h : ¬TotallyPathDisconnectedSpace X) : ¬WeaklyInfiniteDimensionalSpace (ℕ → X) := by
  intro _
  obtain ⟨φ, hφ⟩ := exists_closedEmbedding_hilbertCube_piNat h
  exact not_weaklyInfiniteDimensionalSpace_hilbertCube
    (weaklyInfiniteDimensionalSpace_of_isClosedEmbedding hφ)

/-- If `X` is Hausdorff and not totally path-disconnected, then `ℕ → X` is not
finite-dimensional. -/
theorem piNat_not_finiteDimensional_of_not_totallyPathDisconnected [T2Space X]
    (h : ¬TotallyPathDisconnectedSpace X) : ¬FiniteDimensionalSpace (ℕ → X) := by
  intro _
  obtain ⟨φ, hφ⟩ := exists_closedEmbedding_hilbertCube_piNat h
  exact not_finiteDimensionalSpace_hilbertCube
    (finiteDimensionalSpace_of_isClosedEmbedding hφ)

/-- If `X` is Hausdorff and not totally path-disconnected, then `ℕ → X` does not have dimension at
most one. -/
theorem piNat_not_dimAtMostOne_of_not_totallyPathDisconnected [T2Space X]
    (h : ¬TotallyPathDisconnectedSpace X) : ¬DimAtMostOneSpace (ℕ → X) := by
  intro _
  obtain ⟨φ, hφ⟩ := exists_closedEmbedding_hilbertCube_piNat h
  exact not_dimAtMostOneSpace_hilbertCube (dimAtMostOneSpace_of_isClosedEmbedding hφ)

/-- If `X` is not totally disconnected, then `ℕ → X` does not embed into `ℝ`. -/
theorem piNat_not_embeddableInRealLine_of_not_totallyDisconnected
    (h : ¬TotallyDisconnectedSpace X) : ¬EmbeddableInRealLine (ℕ → X) := by
  intro ⟨f, hf⟩
  have hex : ∃ s : Set X, IsPreconnected s ∧ ¬s.Subsingleton := by
    by_contra hall
    push Not at hall
    exact h ⟨fun s _ hs ↦ hall s hs⟩
  obtain ⟨s, hs, hsnt⟩ := hex
  obtain ⟨x₀, _⟩ := (not_subsingleton_iff.1 hsnt).imp fun _ h ↦ h.1
  let e : X × X → (ℕ → X) := fun p n ↦ match n with
    | 0 => p.1
    | 1 => p.2
    | _ + 2 => x₀
  have he_cont : Continuous e := continuous_pi fun n ↦ by
    cases n with
    | zero => exact continuous_fst
    | succ k =>
      cases k with
      | zero => exact continuous_snd
      | succ _ => exact continuous_const
  let r : (ℕ → X) → X × X := fun g ↦ (g 0, g 1)
  have hr_cont : Continuous r := (continuous_apply 0).prodMk (continuous_apply 1)
  have he_emb : IsEmbedding e := Function.LeftInverse.isEmbedding (fun ⟨_, _⟩ ↦ rfl) hr_cont he_cont
  obtain ⟨a, ha, b, hb, hab⟩ := not_subsingleton_iff.1 hsnt
  let g : X × X → ℝ := f ∘ e
  have hg : IsEmbedding g := hf.comp he_emb
  -- Pick three points in `s ×ˢ s`: `(a, a)`, `(a, b)`, `(b, b)` and use intermediate value on the
  -- complement of the middle value in `s ×ˢ s`.
  have hconn_diff : ∀ v : X × X, IsPreconnected ((s ×ˢ s) \ {v}) := by
    intro ⟨vx, vy⟩
    have ha_ne : a ≠ vx ∨ b ≠ vx := by
      by_contra h1; push Not at h1; exact hab (h1.1.trans h1.2.symm)
    have hb_ne : a ≠ vy ∨ b ≠ vy := by
      by_contra h1; push Not at h1; exact hab (h1.1.trans h1.2.symm)
    obtain ⟨x₁, hx₁s, hx₁ne⟩ : ∃ x₁ ∈ s, x₁ ≠ vx := by
      rcases ha_ne with h1 | h1
      · exact ⟨a, ha, h1⟩
      · exact ⟨b, hb, h1⟩
    obtain ⟨y₁, hy₁s, hy₁ne⟩ : ∃ y₁ ∈ s, y₁ ≠ vy := by
      rcases hb_ne with h1 | h1
      · exact ⟨a, ha, h1⟩
      · exact ⟨b, hb, h1⟩
    have hV : IsPreconnected ({x₁} ×ˢ s) := isPreconnected_singleton.prod hs
    have hH : IsPreconnected (s ×ˢ {y₁}) := hs.prod isPreconnected_singleton
    have hVH : IsPreconnected ({x₁} ×ˢ s ∪ s ×ˢ {y₁}) :=
      hV.union (x₁, y₁) ⟨rfl, hy₁s⟩ ⟨hx₁s, rfl⟩ hH
    have hVH_sub : {x₁} ×ˢ s ∪ s ×ˢ {y₁} ⊆ (s ×ˢ s) \ {(vx, vy)} := by
      rintro ⟨u, w⟩ (⟨rfl, hw⟩ | ⟨hu, rfl⟩)
      · exact ⟨⟨hx₁s, hw⟩, fun hEq ↦ hx₁ne (congrArg Prod.fst hEq)⟩
      · exact ⟨⟨hu, hy₁s⟩, fun hEq ↦ hy₁ne (congrArg Prod.snd hEq)⟩
    have hpt_conn : ∀ p ∈ (s ×ˢ s) \ {(vx, vy)}, ∃ T : Set (X × X),
        IsPreconnected T ∧ (x₁, y₁) ∈ T ∧ p ∈ T ∧
          T ⊆ (s ×ˢ s) \ {(vx, vy)} := by
      rintro ⟨u, w⟩ ⟨⟨hu, hw⟩, hne⟩
      by_cases hux : u ≠ vx
      · refine ⟨({u} ×ˢ s) ∪ ({x₁} ×ˢ s ∪ s ×ˢ {y₁}), ?_, Or.inr (Or.inl ⟨rfl, hy₁s⟩),
          Or.inl ⟨rfl, hw⟩, union_subset ?_ hVH_sub⟩
        · exact (isPreconnected_singleton.prod hs).union (u, y₁)
            ⟨rfl, hy₁s⟩ (Or.inr ⟨hu, rfl⟩) hVH
        · rintro ⟨u', w'⟩ ⟨rfl, hw'⟩
          exact ⟨⟨hu, hw'⟩, fun hEq ↦ hux (congrArg Prod.fst hEq)⟩
      · push Not at hux
        have hwy : w ≠ vy := fun h ↦ hne (Prod.ext hux h)
        refine ⟨(s ×ˢ {w}) ∪ ({x₁} ×ˢ s ∪ s ×ˢ {y₁}), ?_, Or.inr (Or.inl ⟨rfl, hy₁s⟩),
          Or.inl ⟨hu, rfl⟩, union_subset ?_ hVH_sub⟩
        · exact (hs.prod isPreconnected_singleton).union (x₁, w)
            ⟨hx₁s, rfl⟩ (Or.inl ⟨rfl, hw⟩) hVH
        · rintro ⟨u', w'⟩ ⟨hu', rfl⟩
          exact ⟨⟨hu', hw⟩, fun hEq ↦ hwy (congrArg Prod.snd hEq)⟩
    have hunion : (s ×ˢ s) \ {(vx, vy)} =
        ⋃ p : ((s ×ˢ s) \ {(vx, vy)} : Set (X × X)), (hpt_conn p.val p.property).choose := by
      ext q
      simp only [mem_iUnion]
      constructor
      · intro hq
        exact ⟨⟨q, hq⟩, (hpt_conn q hq).choose_spec.2.2.1⟩
      · rintro ⟨p, hqp⟩
        exact (hpt_conn p.val p.property).choose_spec.2.2.2 hqp
    rw [hunion]
    exact isPreconnected_iUnion
      ⟨(x₁, y₁), mem_iInter.2 fun p ↦ (hpt_conn p.val p.property).choose_spec.2.1⟩
      fun p ↦ (hpt_conn p.val p.property).choose_spec.1
  -- Three distinct points in `s ×ˢ s`
  let p₁ : X × X := (a, a)
  let p₂ : X × X := (a, b)
  let p₃ : X × X := (b, b)
  have hp12 : g p₁ ≠ g p₂ := fun hEq ↦ hab (congrArg Prod.snd (hg.injective hEq))
  have hp13 : g p₁ ≠ g p₃ := fun hEq ↦ hab (congrArg Prod.fst (hg.injective hEq))
  have hp23 : g p₂ ≠ g p₃ := fun hEq ↦ hab (congrArg Prod.fst (hg.injective hEq))
  have hmid : ∃ u v w : X × X, u ∈ s ×ˢ s ∧ v ∈ s ×ˢ s ∧ w ∈ s ×ˢ s ∧
      g u < g v ∧ g v < g w := by
    have h1 : p₁ ∈ s ×ˢ s := ⟨ha, ha⟩
    have h2 : p₂ ∈ s ×ˢ s := ⟨ha, hb⟩
    have h3 : p₃ ∈ s ×ˢ s := ⟨hb, hb⟩
    rcases lt_or_gt_of_ne hp12 with h12 | h21 <;>
    rcases lt_or_gt_of_ne hp13 with h13 | h31 <;>
    rcases lt_or_gt_of_ne hp23 with h23 | h32
    · exact ⟨p₁, p₂, p₃, h1, h2, h3, h12, h23⟩
    · exact ⟨p₁, p₃, p₂, h1, h3, h2, h13, h32⟩
    · linarith
    · exact ⟨p₃, p₁, p₂, h3, h1, h2, h31, h12⟩
    · exact ⟨p₂, p₁, p₃, h2, h1, h3, h21, h13⟩
    · linarith
    · exact ⟨p₂, p₃, p₁, h2, h3, h1, h23, h31⟩
    · exact ⟨p₃, p₂, p₁, h3, h2, h1, h32, h21⟩
  obtain ⟨u, v, w, hu, hv, hw, huv, hvw⟩ := hmid
  have himg : IsPreconnected (g '' ((s ×ˢ s) \ {v})) :=
    (hconn_diff v).image g hg.continuous.continuousOn
  have hv_mem : g v ∈ g '' ((s ×ˢ s) \ {v}) :=
    himg.ordConnected.out ⟨u, ⟨hu, fun hEq ↦ huv.ne (congrArg g hEq)⟩, rfl⟩
      ⟨w, ⟨hw, fun hEq ↦ hvw.ne' (congrArg g hEq)⟩, rfl⟩ ⟨huv.le, hvw.le⟩
  obtain ⟨z, ⟨_, hzv⟩, hgz⟩ := hv_mem
  exact hzv (hg.injective hgz)

/-- If `X` is not totally disconnected, then `ℕ → X` has no countable dispersion set. -/
theorem piNat_not_hasCountableDispersionSet_of_not_totallyDisconnected
    (h : ¬TotallyDisconnectedSpace X) : ¬HasCountableDispersionSet (ℕ → X) := by
  intro hcds
  obtain ⟨D, hDc, hDt⟩ := hcds.exists_set
  have hex : ∃ s : Set X, IsPreconnected s ∧ ¬s.Subsingleton := by
    by_contra hall
    push Not at hall
    exact h ⟨fun s _ hs ↦ hall s hs⟩
  obtain ⟨s, hs, hsnt⟩ := hex
  obtain ⟨a, ha, b, hb, hab⟩ := not_subsingleton_iff.1 hsnt
  let code : (ℕ → Bool) → (ℕ → X) := fun c n ↦ if c n then a else b
  have hcode_inj : Injective code := fun c₁ c₂ hEq ↦ funext fun n ↦ by
    have hn := congrFun hEq n
    cases h1 : c₁ n <;> cases h2 : c₂ n
    · rfl
    · simp only [code, h1, h2, Bool.false_eq_true, ↓reduceIte] at hn
      exact absurd hn.symm hab
    · simp only [code, h1, h2, ↓reduceIte, Bool.false_eq_true] at hn
      exact absurd hn hab
    · rfl
  have hunc : ¬(univ : Set (ℕ → Bool)).Countable := by
    intro hc
    obtain ⟨g, hg⟩ := hc.exists_eq_range ⟨fun _ ↦ false, trivial⟩
    let d : ℕ → Bool := fun n ↦ !(g n n)
    have hd : d ∈ range g := hg ▸ trivial
    obtain ⟨k, hk⟩ := hd
    have hkk : g k k = !g k k := congrFun hk k
    cases h : g k k <;> simp [h] at hkk
  let tail : (ℕ → X) → (ℕ → X) := fun f n ↦ f (n + 1)
  have hDtail : (tail '' D).Countable := hDc.image tail
  have hex_c : ∃ c : ℕ → Bool, code c ∉ tail '' D := by
    by_contra hall
    push Not at hall
    exact hunc ((hDtail.preimage hcode_inj).mono fun c _ ↦ hall c)
  obtain ⟨c, hc⟩ := hex_c
  let ι : X → (ℕ → X) := fun x n ↦ match n with
    | 0 => x
    | k + 1 => code c k
  have hι_cont : Continuous ι := continuous_pi fun n ↦ by
    cases n with
    | zero => exact continuous_id
    | succ _ => exact continuous_const
  have hsub : ι '' s ⊆ Dᶜ := by
    rintro _ ⟨x, _, rfl⟩ hmem
    exact hc ⟨ι x, hmem, funext fun k ↦ rfl⟩
  have hss := hDt _ hsub (hs.image ι hι_cont.continuousOn) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  exact hab (congrFun hss 0)

end PiNatTransfers

/-! ### Section 4: General covering-dimension engines -/

section DimensionEngines

open TopologyByExample.SequentialInverseLimit

/-- Iterated bonding map `Y m → Y n` for `n ≤ m` in a sequential inverse system. -/
private def bondMap {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    (f : ∀ n, C(Y (n + 1), Y n)) (n m : ℕ) (hnm : n ≤ m) : C(Y m, Y n) :=
  Nat.leRecOn hnm (fun {k} g ↦ g.comp (f k)) (ContinuousMap.id (Y n))

private theorem bondMap_projection {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    (f : ∀ n, C(Y (n + 1), Y n)) (n m : ℕ) (hnm : n ≤ m) (x : Limit f) :
    bondMap f n m hnm (projection f m x) = projection f n x := by
  induction m, hnm using Nat.le_induction with
  | base =>
    simp only [bondMap, Nat.leRecOn_self, ContinuousMap.id_apply]
  | succ m hnm ih =>
    simp only [bondMap, Nat.leRecOn_succ hnm, ContinuousMap.comp_apply, bonding_projection]
    exact ih

/-- Helper: in a sequential inverse limit, every finite open cylinder is equal to the preimage of
an open set at a single coordinate `N`. -/
private theorem cylinder_eq_preimage_projection {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    (f : ∀ n, C(Y (n + 1), Y n)) (s : Finset ℕ) (U : ∀ n, Set (Y n))
    (hU : ∀ n ∈ s, IsOpen (U n)) :
    ∃ (N : ℕ) (W : Set (Y N)), IsOpen W ∧ cylinder f s U = projection f N ⁻¹' W := by
  let N : ℕ := s.sup id
  let W : Set (Y N) := ⋂ n : s, bondMap f n.val N (Finset.le_sup (f := id) n.property) ⁻¹' U n.val
  have hWo : IsOpen W := isOpen_iInter_of_finite fun n : s ↦
    (hU n.val n.property).preimage
      (bondMap f n.val N (Finset.le_sup (f := id) n.property)).continuous
  refine ⟨N, W, hWo, ?_⟩
  ext x
  simp only [mem_cylinder, mem_preimage, W, mem_iInter]
  constructor
  · intro hx ⟨n, hn⟩
    rw [bondMap_projection f n N (Finset.le_sup (f := id) hn) x]
    exact hx n hn
  · intro hx n hn
    have := hx ⟨n, hn⟩
    rwa [bondMap_projection f n N (Finset.le_sup (f := id) hn) x] at this

/-- A sequential inverse limit of compact Hausdorff spaces of covering dimension at most `d` has
covering dimension at most `d`. -/
theorem sequentialInverseLimit_coveringDimLe {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    [∀ n, CompactSpace (Y n)] [∀ n, T2Space (Y n)]
    (f : ∀ n, C(Y (n + 1), Y n)) {d : ℕ} (hdim : ∀ n, CoveringDimLe (Y n) d) :
    CoveringDimLe (Limit f) d := by
  classical
  have _ : CompactSpace (Limit f) := inferInstance
  intro m U hUo hUcov
  have hpt : ∀ x : Limit f, ∃ (i : Fin m) (n : ℕ) (W : Set (Y n)),
      IsOpen W ∧ x ∈ projection f n ⁻¹' W ∧ projection f n ⁻¹' W ⊆ U i := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hUcov ▸ mem_univ x)
    obtain ⟨S, ⟨s, G, hGo, rfl⟩, hxS, hSU⟩ :=
      (isTopologicalBasis_cylinders f).exists_subset_of_mem_open hi (hUo i)
    obtain ⟨n, W, hWo, hSeq⟩ := cylinder_eq_preimage_projection f s G hGo
    rw [hSeq] at hxS hSU
    exact ⟨i, n, W, hWo, hxS, hSU⟩
  choose idx npt Wpt hWpto hxWpt hWptU using hpt
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Limit f ↦ projection f (npt x) ⁻¹' Wpt x)
    (fun x ↦ (hWpto x).preimage (projection f (npt x)).continuous)
    (fun x _ ↦ mem_iUnion.2 ⟨x, hxWpt x⟩)
  let N : ℕ := t.sup npt
  let O : Fin m → Set (Y N) := fun i ↦
    ⋃ (x : t) (_ : idx x.val = i),
      bondMap f (npt x.val) N (Finset.le_sup (f := npt) x.property) ⁻¹' Wpt x.val
  have hOo : ∀ i, IsOpen (O i) := fun i ↦
    isOpen_iUnion fun x : t ↦ isOpen_iUnion fun _ ↦
      (hWpto x.val).preimage
        (bondMap f (npt x.val) N (Finset.le_sup (f := npt) x.property)).continuous
  have hOsub : ∀ i, projection f N ⁻¹' O i ⊆ U i := by
    intro i z hz
    simp only [mem_preimage, O, mem_iUnion, exists_prop] at hz
    obtain ⟨x, rfl, hzx⟩ := hz
    rw [bondMap_projection] at hzx
    exact hWptU x.val hzx
  let K : Set (Y N) := range (projection f N)
  have hKc : IsClosed K := by
    dsimp only [K]
    rw [← image_univ]
    exact (isCompact_univ.image (projection f N).continuous).isClosed
  have hKcov : (⋃ i : Fin m, (Subtype.val ⁻¹' O i : Set K)) = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨z, hz⟩ := y.property
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    refine mem_iUnion.2 ⟨idx x, ?_⟩
    change y.val ∈ O (idx x)
    rw [← hz]
    simp only [O, mem_iUnion, exists_prop]
    refine ⟨⟨x, hxt⟩, rfl, ?_⟩
    change bondMap f (npt x) N (Finset.le_sup (f := npt) hxt) (projection f N z) ∈ Wpt x
    rwa [bondMap_projection]
  have hKdim : CoveringDimLe K d :=
    coveringDimLe_of_isClosedEmbedding hKc.isClosedEmbedding_subtypeVal (hdim N)
  obtain ⟨VK, hVKo, hVKsub, hVKcov, hVKord⟩ :=
    hKdim m (fun i ↦ Subtype.val ⁻¹' O i) (fun i ↦ (hOo i).preimage continuous_subtype_val) hKcov
  let q : Limit f → K := fun z ↦ ⟨projection f N z, ⟨z, rfl⟩⟩
  have hq : Continuous q := (projection f N).continuous.subtype_mk _
  refine ⟨fun i ↦ q ⁻¹' VK i, fun i ↦ (hVKo i).preimage hq, fun i z hz ↦ hOsub i (hVKsub i hz),
    by rw [← preimage_iUnion, hVKcov, preimage_univ], fun z ↦ hVKord (q z)⟩

/-- Private structure for the inductive countable sum theorem for zero-dimensionality. -/
private structure ClosedPair (X : Type u) [TopologicalSpace X] where
  left : Set X
  right : Set X
  closed_left : IsClosed left
  closed_right : IsClosed right
  disjoint : Disjoint left right

/-- Inductive extension step across a closed zero-dimensional Lindelöf subset of a normal space. -/
private theorem extend_closedPair_zd {X : Type u} [TopologicalSpace X] [NormalSpace X]
    (p : ClosedPair X) {D : Set X} (hDc : IsClosed D) [LindelofSpace D] [ZeroDimensionalSpace D] :
    ∃ q : ClosedPair X, p.left ⊆ interior q.left ∧ p.right ⊆ interior q.right ∧
      D ⊆ interior q.left ∪ interior q.right := by
  let U : Fin 2 → Set D := ![Subtype.val ⁻¹' p.rightᶜ, Subtype.val ⁻¹' p.leftᶜ]
  have hUo : ∀ i, IsOpen (U i) := by
    intro i; fin_cases i
    · exact p.closed_right.isOpen_compl.preimage continuous_subtype_val
    · exact p.closed_left.isOpen_compl.preimage continuous_subtype_val
  have hUcov : (⋃ i, U i) = univ := eq_univ_of_forall fun y ↦ by
    by_cases hy : y.val ∈ p.right
    · exact mem_iUnion.2 ⟨1, fun hyL ↦ Set.disjoint_left.1 p.disjoint hyL hy⟩
    · exact mem_iUnion.2 ⟨0, hy⟩
  obtain ⟨V, hVo, hVU, hVcov, hVord⟩ := zeroDimensional_lindelof_coveringDimLe_zero (X := D)
    2 U hUo hUcov
  have hdisj01 : Disjoint (V 0) (V 1) := by
    refine Set.disjoint_left.2 fun y hy0 hy1 ↦ ?_
    have hsub : ({0, 1} : Set (Fin 2)) ⊆ {i : Fin 2 | y ∈ V i} := by
      rintro i (rfl | rfl) <;> assumption
    have h2 : ({0, 1} : Set (Fin 2)).ncard = 2 := ncard_pair (by decide)
    have hle := hVord y
    have hge := ncard_le_ncard hsub (toFinite _)
    omega
  have hV0c : IsClosed (V 0) := by
    have heq : (V 0)ᶜ = V 1 := by
      ext y
      constructor
      · intro hy0
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hVcov ▸ mem_univ y)
        fin_cases i
        · exact (hy0 hi).elim
        · exact hi
      · intro hy1 hy0
        exact Set.disjoint_left.1 hdisj01 hy0 hy1
    rw [← isOpen_compl_iff, heq]
    exact hVo 1
  have hV1c : IsClosed (V 1) := by
    have heq : (V 1)ᶜ = V 0 := by
      ext y
      constructor
      · intro hy1
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hVcov ▸ mem_univ y)
        fin_cases i
        · exact hi
        · exact (hy1 hi).elim
      · intro hy0 hy1
        exact Set.disjoint_left.1 hdisj01 hy0 hy1
    rw [← isOpen_compl_iff, heq]
    exact hVo 0
  let L : Set X := p.left ∪ (Subtype.val '' V 0)
  let R : Set X := p.right ∪ (Subtype.val '' V 1)
  have hL : IsClosed L := p.closed_left.union (hDc.isClosedEmbedding_subtypeVal.isClosedMap _ hV0c)
  have hR : IsClosed R := p.closed_right.union (hDc.isClosedEmbedding_subtypeVal.isClosedMap _ hV1c)
  have hdisLR : Disjoint L R := by
    refine Set.disjoint_left.2 fun x hxL hxR ↦ ?_
    rcases hxL with hxL | ⟨y, hy0, rfl⟩ <;> rcases hxR with hxR | ⟨z, hz1, hEq⟩
    · exact Set.disjoint_left.1 p.disjoint hxL hxR
    · have hzU : z ∈ U 1 := hVU 1 hz1
      exact hzU (hEq ▸ hxL)
    · have hyU : y ∈ U 0 := hVU 0 hy0
      exact hyU hxR
    · exact Set.disjoint_left.1 hdisj01 hy0 (Subtype.ext hEq ▸ hz1)
  obtain ⟨G, H, hGo, hHo, hLG, hRH, hGH⟩ := normal_separation hL hR hdisLR
  obtain ⟨G', hG'o, hLG', hG'G⟩ := normal_exists_closure_subset hL hGo hLG
  obtain ⟨H', hH'o, hRH', hH'H⟩ := normal_exists_closure_subset hR hHo hRH
  refine ⟨⟨closure G', closure H', isClosed_closure, isClosed_closure,
    hGH.mono hG'G hH'H⟩, ?_, ?_, ?_⟩
  · exact subset_union_left.trans (hLG'.trans hG'o.subset_interior_closure)
  · exact subset_union_left.trans (hRH'.trans hH'o.subset_interior_closure)
  · intro x hxD
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hVcov ▸ mem_univ (⟨x, hxD⟩ : D))
    fin_cases i
    · exact Or.inl (hG'o.subset_interior_closure (hLG' (Or.inr ⟨⟨x, hxD⟩, hi, rfl⟩)))
    · exact Or.inr (hH'o.subset_interior_closure (hRH' (Or.inr ⟨⟨x, hxD⟩, hi, rfl⟩)))

/-- Countable sum theorem for zero-dimensionality in a second-countable regular `T₁` space:
a countable union of closed zero-dimensional subspaces is zero-dimensional. -/
theorem zeroDimensionalSpace_of_countable_isClosed_union {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] [RegularSpace X] [T1Space X]
    (D : ℕ → Set X) (hDc : ∀ n, IsClosed (D n)) (hDcov : (⋃ n, D n) = univ)
    (hDzd : ∀ n, ZeroDimensionalSpace (D n)) : ZeroDimensionalSpace X := by
  classical
  have _ : LindelofSpace X := inferInstance
  have _ : NormalSpace X := inferInstance
  have hsep : ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
      ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint U B := by
    intro A B hA hB hAB
    choose next hnext using fun (n : ℕ) (p : ClosedPair X) ↦
      have _ : ZeroDimensionalSpace (D n) := hDzd n
      extend_closedPair_zd p (hDc n)
    let S : ℕ → ClosedPair X := Nat.rec ⟨A, B, hA, hB, hAB⟩ next
    have hstep : ∀ n : ℕ, (S n).left ⊆ interior (S (n + 1)).left ∧
        (S n).right ⊆ interior (S (n + 1)).right ∧
        D n ⊆ interior (S (n + 1)).left ∪ interior (S (n + 1)).right := fun n ↦ hnext n (S n)
    have hmonoL : Monotone (fun n ↦ (S n).left) :=
      monotone_nat_of_le_succ fun n ↦ (hstep n).1.trans interior_subset
    have hmonoR : Monotone (fun n ↦ (S n).right) :=
      monotone_nat_of_le_succ fun n ↦ (hstep n).2.1.trans interior_subset
    let U : Set X := ⋃ n, interior (S n).left
    let V : Set X := ⋃ n, interior (S n).right
    have hUV : Disjoint U V := by
      refine Set.disjoint_left.2 fun x hxU hxV ↦ ?_
      obtain ⟨n, hn⟩ := mem_iUnion.1 hxU
      obtain ⟨m, hm⟩ := mem_iUnion.1 hxV
      exact (S (max n m)).disjoint.le_bot
        ⟨hmonoL (le_max_left _ _) (interior_subset hn),
          hmonoR (le_max_right _ _) (interior_subset hm)⟩
    have hfull : U ∪ V = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hDcov ▸ mem_univ x)
      rcases (hstep n).2.2 hn with h | h
      · exact Or.inl (mem_iUnion.2 ⟨n + 1, h⟩)
      · exact Or.inr (mem_iUnion.2 ⟨n + 1, h⟩)
    have hcomp : Uᶜ = V := by
      ext x
      have hf : x ∈ U ∪ V := hfull ▸ mem_univ x
      exact ⟨fun hx ↦ hf.resolve_left hx, fun hx hxu ↦ hUV.le_bot ⟨hxu, hx⟩⟩
    have hBU : B ⊆ V := fun x hx ↦ mem_iUnion.2 ⟨1, (hstep 0).2.1 hx⟩
    refine ⟨U, ⟨?_, isOpen_iUnion fun _ ↦ isOpen_interior⟩,
      fun x hx ↦ mem_iUnion.2 ⟨1, (hstep 0).1 hx⟩, hUV.mono_right hBU⟩
    rw [← isOpen_compl_iff, hcomp]
    exact isOpen_iUnion fun _ ↦ isOpen_interior
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) fun x U hx hU ↦ ?_
  obtain ⟨V, hV, hxV, hVU⟩ := hsep {x} Uᶜ isClosed_singleton hU.isClosed_compl (by simpa using hx)
  refine ⟨V, hV, hxV rfl, fun y hy ↦ by_contra fun hyU ↦ hVU.le_bot ⟨hy, hyU⟩⟩

/-- Helper: in a separable metric space `X`, any zero-dimensional subspace `S ⊆ ⋃ i, U i` is
covered by pairwise-disjoint open sets `G i ⊆ U i` of `X`. -/
private theorem metric_open_disjoint_cover_of_zd_subset {X : Type u} [MetricSpace X]
    [SecondCountableTopology X] {m : ℕ} {S : Set X} [ZeroDimensionalSpace S]
    (U : Fin m → Set X) (hUo : ∀ i, IsOpen (U i)) (hSU : S ⊆ ⋃ i, U i) :
    ∃ G : Fin m → Set X, (∀ i, IsOpen (G i)) ∧ Pairwise (Disjoint on G) ∧
      (∀ i, G i ⊆ U i) ∧ S ⊆ ⋃ i, G i := by
  classical
  have hcovS : (⋃ i : Fin m, (Subtype.val ⁻¹' U i : Set S)) = univ := eq_univ_of_forall fun y ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hSU y.property)
    exact mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨W', hW'o, hW'sub, hW'cov, hW'ord⟩ := zeroDimensional_lindelof_coveringDimLe_zero (X := S)
    m (fun i ↦ Subtype.val ⁻¹' U i) (fun i ↦ (hUo i).preimage continuous_subtype_val) hcovS
  have hW'disj : Pairwise (Disjoint on W') := by
    intro i₁ i₂ hne
    refine Set.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
    have hsub : ({i₁, i₂} : Set (Fin m)) ⊆ {i : Fin m | y ∈ W' i} := by
      rintro i (rfl | rfl) <;> assumption
    have h2 : ({i₁, i₂} : Set (Fin m)).ncard = 2 := ncard_pair hne
    have hle := hW'ord y
    have hge := ncard_le_ncard hsub (toFinite _)
    omega
  let W : Fin m → Set X := fun i ↦ Subtype.val '' W' i
  let G : Fin m → Set X := fun i ↦
    if (W i).Nonempty then
      U i ∩ ⋂ (j : Fin m) (_ : j ≠ i) (_ : (W j).Nonempty),
        {x : X | Metric.infDist x (W i) < Metric.infDist x (W j)}
    else ∅
  refine ⟨G, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · by_cases hne : (W i).Nonempty
    · simp only [G, hne, ↓reduceIte]
      exact (hUo i).inter (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_iInter_of_finite fun _ ↦
          isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _))
    · simp [G, hne]
  · intro i₁ i₂ hne
    refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
    by_cases h1 : (W i₁).Nonempty
    · by_cases h2 : (W i₂).Nonempty
      · simp only [G, h1, h2, ↓reduceIte] at hx₁ hx₂
        have hlt1 : Metric.infDist x (W i₁) < Metric.infDist x (W i₂) :=
          mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hx₁.2 i₂) hne.symm) h2
        have hlt2 : Metric.infDist x (W i₂) < Metric.infDist x (W i₁) :=
          mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hx₂.2 i₁) hne) h1
        exact lt_asymm hlt1 hlt2
      · simp [G, h2] at hx₂
    · simp [G, h1] at hx₁
  · by_cases hne : (W i).Nonempty
    · simp only [G, hne, ↓reduceIte]; exact inter_subset_left
    · simp [G, hne]
  · intro x hxS
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hW'cov ▸ mem_univ (⟨x, hxS⟩ : S))
    have hxWi : x ∈ W i := ⟨⟨x, hxS⟩, hi, rfl⟩
    have hWine : (W i).Nonempty := ⟨x, hxWi⟩
    refine mem_iUnion.2 ⟨i, ?_⟩
    simp only [G, hWine, ↓reduceIte]
    refine ⟨hW'sub i hi, mem_iInter.2 fun j ↦ mem_iInter.2 fun hji ↦ mem_iInter.2 fun hWjne ↦ ?_⟩
    have hzero : Metric.infDist x (W i) = 0 := Metric.infDist_zero_of_mem hxWi
    change Metric.infDist x (W i) < Metric.infDist x (W j)
    rw [hzero]
    obtain ⟨O, hOo, hOpre⟩ := isOpen_induced_iff.1 (hW'o i)
    have hxO : x ∈ O := by
      have : (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' O := hOpre.symm ▸ hi
      exact this
    have hnotcl : x ∉ closure (W j) := by
      intro hcl
      obtain ⟨z, hzO, ⟨y, hyj, rfl⟩⟩ := mem_closure_iff.1 hcl O hOo hxO
      have hyi : y ∈ W' i := by rw [← hOpre]; exact hzO
      exact Set.disjoint_left.1 (hW'disj hji.symm) hyi hyj
    exact (Metric.infDist_pos_iff_notMem_closure hWjne).1 hnotcl

/-- If a separable metric space is a union of two zero-dimensional subspaces, it has covering
dimension at most `1`. -/
theorem dimAtMostOne_of_union_two_zeroDimensional {X : Type u} [MetricSpace X]
    [SecondCountableTopology X] (S₁ S₂ : Set X) (hcov : S₁ ∪ S₂ = univ)
    [ZeroDimensionalSpace S₁] [ZeroDimensionalSpace S₂] : DimAtMostOneSpace X := by
  classical
  refine ⟨fun m U hUo hUcov ↦ ?_⟩
  obtain ⟨G₁, hG₁o, hG₁disj, hG₁U, hS₁G₁⟩ :=
    metric_open_disjoint_cover_of_zd_subset (S := S₁) U hUo (by rw [hUcov]; exact subset_univ _)
  obtain ⟨G₂, hG₂o, hG₂disj, hG₂U, hS₂G₂⟩ :=
    metric_open_disjoint_cover_of_zd_subset (S := S₂) U hUo (by rw [hUcov]; exact subset_univ _)
  refine ⟨fun i ↦ G₁ i ∪ G₂ i, fun i ↦ (hG₁o i).union (hG₂o i),
    fun i ↦ union_subset (hG₁U i) (hG₂U i), ?_, ?_⟩
  · refine eq_univ_of_forall fun x ↦ ?_
    rcases (show x ∈ S₁ ∪ S₂ by rw [hcov]; trivial) with hx1 | hx2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hS₁G₁ hx1)
      exact mem_iUnion.2 ⟨i, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hS₂G₂ hx2)
      exact mem_iUnion.2 ⟨i, Or.inr hi⟩
  · intro x
    have hsub : {i : Fin m | x ∈ G₁ i ∪ G₂ i} ⊆ {i : Fin m | x ∈ G₁ i} ∪ {i : Fin m | x ∈ G₂ i} :=
      fun _ h ↦ h
    have h1 : {i : Fin m | x ∈ G₁ i}.ncard ≤ 1 := by
      refine (Set.ncard_le_one_iff (hs := toFinite _)).2 fun {i₁ i₂} h₁ h₂ ↦ ?_
      by_contra hne
      exact Set.disjoint_left.1 (hG₁disj hne) h₁ h₂
    have h2 : {i : Fin m | x ∈ G₂ i}.ncard ≤ 1 := by
      refine (Set.ncard_le_one_iff (hs := toFinite _)).2 fun {i₁ i₂} h₁ h₂ ↦ ?_
      by_contra hne
      exact Set.disjoint_left.1 (hG₂disj hne) h₁ h₂
    exact (ncard_le_ncard hsub (toFinite _)).trans ((ncard_union_le _ _).trans (by omega))

/-- Every separable metric space with small inductive dimension at most `1` decomposes as a union
of two zero-dimensional subspaces. -/
theorem exists_two_zeroDimensional_cover_of_ind_le_one {X : Type u} [MetricSpace X]
    [SecondCountableTopology X] [hdim : HasSmallInductiveDimensionLE X 1] :
    ∃ S₁ S₂ : Set X, S₁ ∪ S₂ = univ ∧ ZeroDimensionalSpace S₁ ∧ ZeroDimensionalSpace S₂ := by
  classical
  cases hdim with
  | succ _ B hBbas hBfr =>
    obtain ⟨B₁, hB₁c, -, hB₁bas⟩ := TopologicalSpace.exists_countable_basis X
    let P : Set (Set X × Set X) :=
      {p | p.1 ∈ B₁ ∧ p.2 ∈ B₁ ∧ ∃ U ∈ B, p.1 ⊆ U ∧ U ⊆ p.2}
    have hPc : P.Countable :=
      (hB₁c.prod hB₁c).mono (show P ⊆ B₁ ×ˢ B₁ from fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
    have _ : Countable P := hPc.to_subtype
    let pick : P → Set X := fun p ↦ p.property.2.2.choose
    have hpick_spec : ∀ p : P, pick p ∈ B ∧ p.val.1 ⊆ pick p ∧ pick p ⊆ p.val.2 :=
      fun p ↦ p.property.2.2.choose_spec
    let B₀ : Set (Set X) := range pick
    have hB₀sub : B₀ ⊆ B := by rintro _ ⟨p, rfl⟩; exact (hpick_spec p).1
    have hB₀c : B₀.Countable := countable_range pick
    have hB₀bas : IsTopologicalBasis B₀ :=
      isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hBbas.isOpen (hB₀sub hU))
        fun x W hxW hWo ↦ by
        obtain ⟨V₂, hV₂B₁, hxV₂, hV₂W⟩ := hB₁bas.exists_subset_of_mem_open hxW hWo
        obtain ⟨U, hUB, hxU, hUV₂⟩ :=
          hBbas.exists_subset_of_mem_open hxV₂ (hB₁bas.isOpen hV₂B₁)
        obtain ⟨V₁, hV₁B₁, hxV₁, hV₁U⟩ :=
          hB₁bas.exists_subset_of_mem_open hxU (hBbas.isOpen hUB)
        let p : P := ⟨(V₁, V₂), hV₁B₁, hV₂B₁, U, hUB, hV₁U, hUV₂⟩
        exact ⟨pick p, ⟨p, rfl⟩, (hpick_spec p).2.1 hxV₁, (hpick_spec p).2.2.trans hV₂W⟩
    let F : Set X := ⋃ U ∈ B₀, frontier U
    let Z : Set X := Fᶜ
    have hZzd : ZeroDimensionalSpace Z := by
      rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
      refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) fun z W hzW hWo ↦ ?_
      obtain ⟨O, hOo, hOpre⟩ := isOpen_induced_iff.1 hWo
      have hzO : z.val ∈ O := by
        have : z ∈ Subtype.val ⁻¹' O := hOpre.symm ▸ hzW
        exact this
      obtain ⟨U, hUB₀, hzU, hUO⟩ := hB₀bas.exists_subset_of_mem_open hzO hOo
      have hUo : IsOpen U := hB₀bas.isOpen hUB₀
      refine ⟨Subtype.val ⁻¹' U, ⟨?_, hUo.preimage continuous_subtype_val⟩, hzU,
        fun y hy ↦ hOpre ▸ hUO hy⟩
      have heq : (Subtype.val ⁻¹' U : Set Z) = Subtype.val ⁻¹' (closure U) := by
        ext y
        simp only [mem_preimage]
        refine ⟨fun hy ↦ subset_closure hy, fun hy ↦ ?_⟩
        by_contra hnot
        have hfr : y.val ∈ frontier U := ⟨hy, by rwa [hUo.interior_eq]⟩
        exact y.property (mem_iUnion₂.2 ⟨U, hUB₀, hfr⟩)
      rw [heq]
      exact isClosed_closure.preimage continuous_subtype_val
    have hFzd : ZeroDimensionalSpace F := by
      rcases B₀.eq_empty_or_nonempty with hB₀e | hB₀ne
      · have hFe : F = ∅ := by simp [F, hB₀e]
        have _ : IsEmpty F := ⟨fun ⟨y, hy⟩ ↦ by rw [hFe] at hy; exact hy⟩
        infer_instance
      · obtain ⟨enum, henum⟩ := hB₀c.exists_eq_range hB₀ne
        let D : ℕ → Set F := fun n ↦ Subtype.val ⁻¹' frontier (enum n)
        refine zeroDimensionalSpace_of_countable_isClosed_union D
          (fun n ↦ isClosed_frontier.preimage continuous_subtype_val) ?_ fun n ↦ ?_
        · refine eq_univ_of_forall fun y ↦ ?_
          obtain ⟨U, hUB₀, hyU⟩ := mem_iUnion₂.1 y.property
          rw [henum] at hUB₀
          obtain ⟨n, rfl⟩ := hUB₀
          exact mem_iUnion.2 ⟨n, hyU⟩
        · have hmem : enum n ∈ B := hB₀sub (henum.symm ▸ mem_range_self n)
          have _ : ZeroDimensionalSpace (frontier (enum n)) := hBfr (enum n) hmem
          let ι : D n → frontier (enum n) := fun y ↦ ⟨y.val.val, y.property⟩
          have hι : IsInducing ι := by
            have hcomp : (Subtype.val : frontier (enum n) → X) ∘ ι =
                (Subtype.val : F → X) ∘ (Subtype.val : D n → F) := rfl
            exact (IsInducing.subtypeVal (t := frontier (enum n))).of_comp_iff.1
              (by rw [hcomp]; exact IsInducing.subtypeVal.comp IsInducing.subtypeVal)
          exact zeroDimensionalSpace_of_isInducing hι
    exact ⟨F, Z, union_compl_self F, hFzd, hZzd⟩

/-- Every separable metric space with small inductive dimension at most `1` has covering dimension
at most `1`. -/
theorem dimAtMostOne_of_smallInductiveDimensionLE_one {X : Type u} [MetricSpace X]
    [SecondCountableTopology X] [HasSmallInductiveDimensionLE X 1] : DimAtMostOneSpace X := by
  obtain ⟨S₁, S₂, hcov, h1, h2⟩ := exists_two_zeroDimensional_cover_of_ind_le_one (X := X)
  exact dimAtMostOne_of_union_two_zeroDimensional S₁ S₂ hcov

/-- Adjoining a single closed point to a separable metric space that is a union of two
zero-dimensional subspaces yields a union of two zero-dimensional subspaces. -/
theorem exists_two_zeroDimensional_cover_insert_point {X : Type u} [MetricSpace X]
    [SecondCountableTopology X] (p : X)
    (hcompl : ∃ S₁ S₂ : Set ({x : X // x ≠ p}),
      S₁ ∪ S₂ = univ ∧ ZeroDimensionalSpace S₁ ∧ ZeroDimensionalSpace S₂) :
    ∃ T₁ T₂ : Set X, T₁ ∪ T₂ = univ ∧ ZeroDimensionalSpace T₁ ∧ ZeroDimensionalSpace T₂ := by
  obtain ⟨S₁, S₂, hcov, h1, h2⟩ := hcompl
  let T₁ : Set X := insert p (Subtype.val '' S₁)
  let T₂ : Set X := Subtype.val '' S₂
  have hTcov : T₁ ∪ T₂ = univ := eq_univ_of_forall fun x ↦ by
    by_cases hxp : x = p
    · subst hxp; exact Or.inl (Or.inl rfl)
    · rcases (show (⟨x, hxp⟩ : {z : X // z ≠ p}) ∈ S₁ ∪ S₂ by rw [hcov]; trivial) with h | h
      · exact Or.inl (Or.inr ⟨⟨x, hxp⟩, h, rfl⟩)
      · exact Or.inr ⟨⟨x, hxp⟩, h, rfl⟩
  have hT₂ : ZeroDimensionalSpace T₂ := by
    have hmem : ∀ y : T₂, ∃ z ∈ S₂, z.val = y.val := fun y ↦ y.property
    let ι : T₂ → S₂ := fun y ↦ ⟨(hmem y).choose, (hmem y).choose_spec.1⟩
    have hι : IsInducing ι := by
      have hcomp : ((Subtype.val : {z : X // z ≠ p} → X) ∘ (Subtype.val : S₂ → _)) ∘ ι =
          Subtype.val := by
        funext y; exact (hmem y).choose_spec.2
      have hind : IsInducing ((Subtype.val : {z : X // z ≠ p} → X) ∘ (Subtype.val : S₂ → _)) :=
        (IsInducing.induced _).comp IsInducing.subtypeVal
      exact (hind.of_comp_iff (f := ι)).1 (by rw [hcomp]; exact IsInducing.subtypeVal)
    exact zeroDimensionalSpace_of_isInducing hι
  have hT₁ : ZeroDimensionalSpace T₁ := by
    let D : ℕ → Set T₁ := fun n ↦
      match n with
      | 0 => {y : T₁ | y.val = p}
      | k + 1 => {y : T₁ | (1 : ℝ) / ((k : ℝ) + 1) ≤ dist y.val p}
    refine zeroDimensionalSpace_of_countable_isClosed_union D (fun n ↦ ?_) ?_ fun n ↦ ?_
    · cases n with
      | zero => exact isClosed_eq continuous_subtype_val continuous_const
      | succ k => exact isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)
    · refine eq_univ_of_forall fun y ↦ ?_
      by_cases hyp : y.val = p
      · exact mem_iUnion.2 ⟨0, hyp⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 hyp)
        exact mem_iUnion.2 ⟨k + 1, hk.le⟩
    · cases n with
      | zero =>
        have _ : Subsingleton (D 0) :=
          ⟨fun a b ↦ Subtype.ext (Subtype.ext (a.property.trans b.property.symm))⟩
        infer_instance
      | succ k =>
        have hne : ∀ y : D (k + 1), y.val.val ≠ p := fun y hp ↦ by
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          have hle : 1 / ((k : ℝ) + 1) ≤ dist y.val.val p := y.property
          rw [hp, dist_self] at hle
          linarith
        have hmemS₁ : ∀ y : D (k + 1), ∃ z ∈ S₁, z.val = y.val.val := fun y ↦ by
          rcases y.val.property with hp | ⟨z, hz, hEq⟩
          · exact (hne y hp).elim
          · exact ⟨z, hz, hEq⟩
        let ι : D (k + 1) → S₁ := fun y ↦ ⟨(hmemS₁ y).choose, (hmemS₁ y).choose_spec.1⟩
        have hι : IsInducing ι := by
          have hcomp : ((Subtype.val : {z : X // z ≠ p} → X) ∘ (Subtype.val : S₁ → _)) ∘ ι =
              (Subtype.val : T₁ → X) ∘ (Subtype.val : D (k + 1) → T₁) := by
            funext y; exact (hmemS₁ y).choose_spec.2
          have hind : IsInducing ((Subtype.val : {z : X // z ≠ p} → X) ∘ (Subtype.val : S₁ → _)) :=
            (IsInducing.induced _).comp IsInducing.subtypeVal
          exact (hind.of_comp_iff (f := ι)).1
            (by rw [hcomp]; exact IsInducing.subtypeVal.comp IsInducing.subtypeVal)
        exact zeroDimensionalSpace_of_isInducing hι
  exact ⟨T₁, T₂, hTcov, hT₁, hT₂⟩

/-- A union of two closed subspaces of a separable metric space, each decomposing into two
zero-dimensional subspaces, also decomposes into two zero-dimensional subspaces. -/
theorem exists_two_zeroDimensional_cover_union_two_isClosed {X : Type u} [MetricSpace X]
    [SecondCountableTopology X] {A B : Set X} (hBc : IsClosed B) (hAB : A ∪ B = univ)
    (hA : ∃ A₁ A₂ : Set A, A₁ ∪ A₂ = univ ∧ ZeroDimensionalSpace A₁ ∧ ZeroDimensionalSpace A₂)
    (hB : ∃ B₁ B₂ : Set B, B₁ ∪ B₂ = univ ∧ ZeroDimensionalSpace B₁ ∧ ZeroDimensionalSpace B₂) :
    ∃ T₁ T₂ : Set X, T₁ ∪ T₂ = univ ∧ ZeroDimensionalSpace T₁ ∧ ZeroDimensionalSpace T₂ := by
  obtain ⟨A₁, A₂, hAcov, hA1, hA2⟩ := hA
  obtain ⟨B₁, B₂, hBcov, hB1, hB2⟩ := hB
  have hmerge : ∀ (P : Set A) (Q : Set B), ZeroDimensionalSpace P → ZeroDimensionalSpace Q →
      ZeroDimensionalSpace (((Subtype.val '' P) \ B) ∪ (Subtype.val '' Q) : Set X) := by
    intro P Q _ _
    let S : Set X := ((Subtype.val '' P) \ B) ∪ (Subtype.val '' Q)
    by_cases hBne : B.Nonempty
    · let D : ℕ → Set S := fun n ↦
        match n with
        | 0 => {y : S | y.val ∈ B}
        | k + 1 => {y : S | (1 : ℝ) / ((k : ℝ) + 1) ≤ Metric.infDist y.val B}
      refine zeroDimensionalSpace_of_countable_isClosed_union D (fun n ↦ ?_) ?_ fun n ↦ ?_
      · cases n with
        | zero => exact hBc.preimage continuous_subtype_val
        | succ k =>
          exact isClosed_le continuous_const
            (Metric.continuous_infDist_pt B |>.comp continuous_subtype_val)
      · refine eq_univ_of_forall fun y ↦ ?_
        by_cases hyB : y.val ∈ B
        · exact mem_iUnion.2 ⟨0, hyB⟩
        · have hpos : 0 < Metric.infDist y.val B := (hBc.notMem_iff_infDist_pos hBne).1 hyB
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
          exact mem_iUnion.2 ⟨k + 1, hk.le⟩
      · cases n with
        | zero =>
          have hmemQ : ∀ y : D 0, ∃ q ∈ Q, q.val = y.val.val := fun y ↦ by
            rcases y.val.property with ⟨_, hnotB⟩ | ⟨q, hq, hEq⟩
            · exact (hnotB y.property).elim
            · exact ⟨q, hq, hEq⟩
          let ι : D 0 → Q := fun y ↦ ⟨(hmemQ y).choose, (hmemQ y).choose_spec.1⟩
          have hι : IsInducing ι := by
            have hcomp : ((Subtype.val : B → X) ∘ (Subtype.val : Q → B)) ∘ ι =
                (Subtype.val : S → X) ∘ (Subtype.val : D 0 → S) := by
              funext y; exact (hmemQ y).choose_spec.2
            have hind : IsInducing ((Subtype.val : B → X) ∘ (Subtype.val : Q → B)) :=
              IsInducing.subtypeVal.comp IsInducing.subtypeVal
            exact (hind.of_comp_iff (f := ι)).1
              (by rw [hcomp]; exact IsInducing.subtypeVal.comp IsInducing.subtypeVal)
          exact zeroDimensionalSpace_of_isInducing hι
        | succ k =>
          have hmemP : ∀ y : D (k + 1), ∃ p ∈ P, p.val = y.val.val := fun y ↦ by
            have hnotB : y.val.val ∉ B := fun hyB ↦ by
              have h0 : Metric.infDist y.val.val B = 0 := Metric.infDist_zero_of_mem hyB
              have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ Metric.infDist y.val.val B := y.property
              have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
              linarith
            rcases y.val.property with ⟨⟨p, hp, hEq⟩, _⟩ | ⟨q, _, hEq⟩
            · exact ⟨p, hp, hEq⟩
            · exact (hnotB (hEq ▸ q.property)).elim
          let ι : D (k + 1) → P := fun y ↦ ⟨(hmemP y).choose, (hmemP y).choose_spec.1⟩
          have hι : IsInducing ι := by
            have hcomp : ((Subtype.val : A → X) ∘ (Subtype.val : P → A)) ∘ ι =
                (Subtype.val : S → X) ∘ (Subtype.val : D (k + 1) → S) := by
              funext y; exact (hmemP y).choose_spec.2
            have hind : IsInducing ((Subtype.val : A → X) ∘ (Subtype.val : P → A)) :=
              IsInducing.subtypeVal.comp IsInducing.subtypeVal
            exact (hind.of_comp_iff (f := ι)).1
              (by rw [hcomp]; exact IsInducing.subtypeVal.comp IsInducing.subtypeVal)
          exact zeroDimensionalSpace_of_isInducing hι
    · have hmemP : ∀ y : S, ∃ p ∈ P, p.val = y.val := fun y ↦ by
        rcases y.property with ⟨⟨p, hp, hEq⟩, _⟩ | ⟨q, _, _⟩
        · exact ⟨p, hp, hEq⟩
        · exact (hBne ⟨q.val, q.property⟩).elim
      let ι : S → P := fun y ↦ ⟨(hmemP y).choose, (hmemP y).choose_spec.1⟩
      have hι : IsInducing ι := by
        have hcomp : ((Subtype.val : A → X) ∘ (Subtype.val : P → A)) ∘ ι = Subtype.val := by
          funext y; exact (hmemP y).choose_spec.2
        have hind : IsInducing ((Subtype.val : A → X) ∘ (Subtype.val : P → A)) :=
          IsInducing.subtypeVal.comp IsInducing.subtypeVal
        exact (hind.of_comp_iff (f := ι)).1 (by rw [hcomp]; exact IsInducing.subtypeVal)
      exact zeroDimensionalSpace_of_isInducing hι
  refine ⟨((Subtype.val '' A₁) \ B) ∪ (Subtype.val '' B₁),
    ((Subtype.val '' A₂) \ B) ∪ (Subtype.val '' B₂), ?_, hmerge A₁ B₁ hA1 hB1, hmerge A₂ B₂ hA2 hB2⟩
  refine eq_univ_of_forall fun x ↦ ?_
  by_cases hxB : x ∈ B
  · rcases (show (⟨x, hxB⟩ : B) ∈ B₁ ∪ B₂ by rw [hBcov]; trivial) with h1 | h2
    · exact Or.inl (Or.inr ⟨⟨x, hxB⟩, h1, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨x, hxB⟩, h2, rfl⟩)
  · have hxA : x ∈ A := (show x ∈ A ∪ B by rw [hAB]; trivial).resolve_right hxB
    rcases (show (⟨x, hxA⟩ : A) ∈ A₁ ∪ A₂ by rw [hAcov]; trivial) with h1 | h2
    · exact Or.inl (Or.inl ⟨⟨⟨x, hxA⟩, h1, rfl⟩, hxB⟩)
    · exact Or.inr (Or.inl ⟨⟨⟨x, hxA⟩, h2, rfl⟩, hxB⟩)

end DimensionEngines

/-! ## Section 5: Evaluations on classic Polish spaces -/

section PolishSpaceEvaluations

/-! ### 5A. Dyadic solenoid and bucket-handle continuum -/

/-- The dyadic solenoid has covering dimension at most `1` (as a sequential inverse limit of
circles). -/
theorem dyadicSolenoid_dimAtMostOne : DimAtMostOneSpace DyadicSolenoid.Space :=
  ⟨sequentialInverseLimit_coveringDimLe (Y := fun _ : ℕ ↦ Circle) (fun _ ↦ DyadicSolenoid.square)
    (fun _ ↦ circle_dimAtMostOne.out)⟩

/-- The bucket-handle continuum has covering dimension at most `1` (as a sequential inverse limit
of unit intervals). -/
theorem bucketHandle_dimAtMostOne : DimAtMostOneSpace BucketHandle.Space :=
  ⟨sequentialInverseLimit_coveringDimLe (Y := fun _ : ℕ ↦ unitInterval)
    (fun _ ↦ BucketHandle.tent) (fun _ ↦ unitInterval_dimAtMostOne.out)⟩

/-- The dyadic solenoid is not countable dense homogeneous: it contains a countable dense subset
contained in a single path-component (the rational image of the one-parameter subgroup), and adding
a point from another path-component yields a second countable dense subset that cannot be mapped
onto the first by any homeomorphism. -/
theorem dyadicSolenoid_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace DyadicSolenoid.Space := by
  intro ⟨hcdh⟩
  let coord : ℕ → C(ℝ, Circle) := fun n ↦
    { toFun := fun t ↦ Circle.exp (t / (2 : ℝ) ^ n)
      continuous_toFun := by fun_prop }
  have hbond : ∀ n (t : ℝ), DyadicSolenoid.square (coord (n + 1) t) = coord n t := fun n t ↦ by
    change Circle.exp (t / (2 : ℝ) ^ (n + 1)) ^ 2 = Circle.exp (t / (2 : ℝ) ^ n)
    rw [← Circle.exp_natCast_mul]
    congr 1
    rw [pow_succ]
    ring
  let wind : C(ℝ, DyadicSolenoid.Space) :=
    SequentialInverseLimit.lift (X := fun _ ↦ Circle) (fun _ ↦ DyadicSolenoid.square) coord hbond
  let D₁ : Set DyadicSolenoid.Space := range fun q : ℚ ↦ wind (q : ℝ)
  have hD₁c : D₁.Countable := countable_range _
  have hD₁d : Dense D₁ := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨x, hxU⟩ := hUne
    obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.1 hUo
    have hxV : x.val ∈ V := by
      have : x ∈ Subtype.val ⁻¹' V := hVeq.symm ▸ hxU
      exact this
    obtain ⟨s, W, hW, hWsub⟩ := isOpen_pi_iff.1 hVo x.val hxV
    let N : ℕ := s.sup id
    have hcontN : ∀ n ∈ s, Continuous fun z : Circle ↦ (DyadicSolenoid.square^[N - n]) z :=
      fun n _ ↦ Continuous.iterate DyadicSolenoid.square.continuous (N - n)
    let O : Set Circle := ⋂ n : s, (fun z ↦ (DyadicSolenoid.square^[N - n.val]) z) ⁻¹' W n.val
    have hOo : IsOpen O :=
      isOpen_iInter_of_finite fun n ↦ (hW n.val n.property).1.preimage (hcontN n.val n.property)
    have hxNO : x.val N ∈ O := by
      refine mem_iInter.2 fun n ↦ ?_
      have hle : n.val ≤ N := Finset.le_sup (f := id) n.property
      have hcompat : (DyadicSolenoid.square^[N - n.val]) (x.val N) = x.val n.val := by
        have hstep : ∀ d, (DyadicSolenoid.square^[d]) (x.val (n.val + d)) = x.val n.val := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            rw [Function.iterate_succ_apply]
            have hb : DyadicSolenoid.square (x.val (n.val + d + 1)) = x.val (n.val + d) :=
              x.property (n.val + d)
            rw [show n.val + (d + 1) = n.val + d + 1 by omega, hb, ih]
        have := hstep (N - n.val)
        rwa [Nat.add_sub_of_le hle] at this
      change (DyadicSolenoid.square^[N - n.val]) (x.val N) ∈ W n.val
      rw [hcompat]
      exact (hW n.val n.property).2
    obtain ⟨t, ht⟩ := Circle.exp_surjective (x.val N)
    have ht_open : IsOpen ((fun r : ℝ ↦ Circle.exp (r / (2 : ℝ) ^ N)) ⁻¹' O) :=
      hOo.preimage (by fun_prop)
    have ht_mem : t * (2 : ℝ) ^ N ∈ (fun r : ℝ ↦ Circle.exp (r / (2 : ℝ) ^ N)) ⁻¹' O := by
      change Circle.exp (t * (2 : ℝ) ^ N / (2 : ℝ) ^ N) ∈ O
      rw [mul_div_cancel_right₀ t (by positivity : (2 : ℝ) ^ N ≠ 0), ht]
      exact hxNO
    obtain ⟨q, hr_mem⟩ := Rat.denseRange_cast.exists_mem_open ht_open ⟨_, ht_mem⟩
    refine ⟨wind (q : ℝ), ?_, ⟨q, rfl⟩⟩
    rw [← hVeq]
    apply hWsub
    intro n hn
    have hle : n ≤ N := Finset.le_sup (f := id) hn
    have hmem : (DyadicSolenoid.square^[N - n]) (Circle.exp ((q : ℝ) / (2 : ℝ) ^ N)) ∈ W n :=
      mem_iInter.1 hr_mem ⟨n, hn⟩
    have hcompat : (DyadicSolenoid.square^[N - n]) ((wind (q : ℝ)).val N) =
        (wind (q : ℝ)).val n := by
      have hstep : ∀ d, (DyadicSolenoid.square^[d]) ((wind (q : ℝ)).val (n + d)) =
          (wind (q : ℝ)).val n := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [Function.iterate_succ_apply]
          have hb : DyadicSolenoid.square ((wind (q : ℝ)).val (n + d + 1)) =
              (wind (q : ℝ)).val (n + d) := (wind (q : ℝ)).property (n + d)
          rw [show n + (d + 1) = n + d + 1 by omega, hb, ih]
      have := hstep (N - n)
      rwa [Nat.add_sub_of_le hle] at this
    change (wind (q : ℝ)).val n ∈ W n
    rw [← hcompat]
    exact hmem
  have hD₁_joined : ∀ a ∈ D₁, ∀ b ∈ D₁, Joined a b := by
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩
    exact (PathConnectedSpace.joined (q₁ : ℝ) (q₂ : ℝ)).map wind.continuous
  have hex_not_joined : ∃ w : DyadicSolenoid.Space, ¬Joined (wind 0) w := by
    by_contra h
    push Not at h
    apply DyadicSolenoid.not_pathPreconnectedSpace
    refine ⟨fun x y ↦ (h x).symm.trans (h y)⟩
  obtain ⟨w, hw⟩ := hex_not_joined
  let D₂ : Set DyadicSolenoid.Space := insert w D₁
  have hD₂c : D₂.Countable := hD₁c.insert w
  have hD₂d : Dense D₂ := hD₁d.mono (subset_insert w D₁)
  obtain ⟨h, hh⟩ := hcdh D₁ D₂ hD₁c hD₁d hD₂c hD₂d
  have hw_img : w ∈ h '' D₁ := hh.symm ▸ mem_insert w D₁
  have h0_img : wind 0 ∈ h '' D₁ := hh.symm ▸ mem_insert_of_mem w ⟨0, by simp⟩
  obtain ⟨a, ha, haEq⟩ := h0_img
  obtain ⟨b, hb, hbEq⟩ := hw_img
  have hj : Joined (wind 0) w := by
    rw [← haEq, ← hbEq]
    exact (hD₁_joined a ha b hb).map h.continuous
  exact hw hj

/-! ### 5B. Erdős spaces and dispersion-point spaces -/

/-- Complete Erdős space has covering dimension at most `1`. -/
theorem completeErdos_dimAtMostOne : DimAtMostOneSpace CompleteErdos :=
  dimAtMostOne_of_smallInductiveDimensionLE_one

/-- Rational-coordinate Erdős space has covering dimension at most `1`. -/
theorem erdosSpace_dimAtMostOne : DimAtMostOneSpace ErdosSpace :=
  dimAtMostOne_of_smallInductiveDimensionLE_one

/-- Dyadic complete Erdős space has covering dimension at most `1`. -/
theorem completeErdosSpace_dimAtMostOne : DimAtMostOneSpace CompleteErdosSpace := by
  have _ : HasSmallInductiveDimensionLE CompleteErdosSpace 1 :=
    CompleteErdosSpace.isometry_inclusion.isEmbedding.isInducing.hasSmallInductiveDimensionLT
      ErdosSpace.smallInductiveDimensionLE_one
  exact dimAtMostOne_of_smallInductiveDimensionLE_one

/-- The complete Erdős dispersion-point space has covering dimension at most `1`. -/
theorem completeErdosDispersion_dimAtMostOne : DimAtMostOneSpace CompleteErdosInfinity := by
  have _ : HasSmallInductiveDimensionLE CompleteErdosSpace 1 :=
    CompleteErdosSpace.isometry_inclusion.isEmbedding.isInducing.hasSmallInductiveDimensionLT
      ErdosSpace.smallInductiveDimensionLE_one
  have e : {z : CompleteErdosInfinity // z ≠ CompleteErdosInfinity.point} ≃ₜ
      CompleteErdosSpace :=
    { toFun := CompleteErdosInfinity.punctureRecover
      invFun := fun x ↦ ⟨CompleteErdosInfinity.ofErdos x, CompleteErdosInfinity.ofErdos_ne_point x⟩
      left_inv := fun z ↦ Subtype.ext (CompleteErdosInfinity.ofErdos_punctureRecover z)
      right_inv := fun x ↦ Subtype.ext (NormInfinity.recover_embed x.val)
      continuous_toFun := CompleteErdosInfinity.continuous_punctureRecover
      continuous_invFun := CompleteErdosInfinity.continuous_ofErdos.subtype_mk _ }
  have _ : HasSmallInductiveDimensionLE
      {z : CompleteErdosInfinity // z ≠ CompleteErdosInfinity.point} 1 :=
    e.isEmbedding.isInducing.hasSmallInductiveDimensionLT inferInstance
  obtain ⟨A', B', hcov, hA', hB'⟩ :=
    exists_two_zeroDimensional_cover_insert_point CompleteErdosInfinity.point
      (exists_two_zeroDimensional_cover_of_ind_le_one (X := {z : CompleteErdosInfinity //
        z ≠ CompleteErdosInfinity.point}))
  exact dimAtMostOne_of_union_two_zeroDimensional A' B' hcov

/-- The complete Erdős dispersion-point space is nowhere locally compact. -/
theorem completeErdosDispersion_nowhereLocallyCompact :
    NowhereLocallyCompactSpace CompleteErdosInfinity := by
  by_contra hnlc
  have _ : PunctiformSpace CompleteErdosInfinity := biconnected_t2_punctiform
  have hsub : Subsingleton CompleteErdosInfinity :=
    connected_t2_punctiform_not_nowhereLocallyCompact_subsingleton hnlc
  exact CompleteErdosInfinity.ofErdos_ne_point 0 (hsub.elim _ _)

/-- Deleting any non-apex point from the complete Erdős dispersion space leaves a connected set. -/
private theorem isPreconnected_compl_ofErdos (a : CompleteErdosSpace) :
    IsPreconnected ({CompleteErdosInfinity.ofErdos a}ᶜ : Set CompleteErdosInfinity) := by
  rw [isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_clopen]
  intro U hU
  let q := CompleteErdosInfinity.ofErdos a
  let pt : ({q}ᶜ : Set CompleteErdosInfinity) :=
    ⟨CompleteErdosInfinity.point, (CompleteErdosInfinity.ofErdos_ne_point a).symm⟩
  have hempty : ∀ V : Set ({q}ᶜ : Set CompleteErdosInfinity), IsClopen V → pt ∉ V → V = ∅ := by
    intro V hV hptV
    refine eq_empty_of_forall_notMem fun y hyV ↦ ?_
    have hy_ne_pt : y.val ≠ CompleteErdosInfinity.point := fun h ↦
      hptV (by convert hyV using 1; exact Subtype.ext h.symm)
    obtain hpt | ⟨x, hxEq⟩ := CompleteErdosInfinity.eq_point_or_mem_range y.val
    · exact hy_ne_pt hpt
    have hxa : x ≠ a := fun h ↦ y.property (mem_singleton_iff.2 (by rw [← hxEq, h]))
    obtain ⟨W, hWcl, hxW, haW⟩ := exists_isClopen_of_totally_separated hxa
    have hq_open : IsOpen ({q}ᶜ : Set CompleteErdosInfinity) := isClosed_singleton.isOpen_compl
    have hVimg_open : IsOpen (Subtype.val '' V) :=
      hq_open.isOpenMap_subtype_val V hV.isOpen
    have hpt_not_Vimg : CompleteErdosInfinity.point ∉ Subtype.val '' V := by
      rintro ⟨z, hzV, hzEq⟩
      exact hptV (by convert hzV using 1; exact Subtype.ext hzEq.symm)
    have hVimg_nhds : (Subtype.val '' V)ᶜ ∈ 𝓝 CompleteErdosInfinity.point := by
      have hopen : IsOpen ((Subtype.val '' V)ᶜ \ {q}) := by
        have hcomp_open : IsOpen (Subtype.val '' (Vᶜ)) :=
          hq_open.isOpenMap_subtype_val Vᶜ hV.isClosed.isOpen_compl
        have heq : (Subtype.val '' V)ᶜ \ {q} = Subtype.val '' (Vᶜ) := by
          ext z
          simp only [Set.mem_sdiff, mem_compl_iff, mem_image, mem_singleton_iff]
          constructor
          · rintro ⟨hzV, hzq⟩
            exact ⟨⟨z, hzq⟩, fun h ↦ hzV ⟨⟨z, hzq⟩, h, rfl⟩, rfl⟩
          · rintro ⟨w, hw, rfl⟩
            exact ⟨fun ⟨w', hw', hEq⟩ ↦ hw (Subtype.ext hEq ▸ hw'), w.property⟩
        rw [heq]
        exact hcomp_open
      exact Filter.mem_of_superset
        (hopen.mem_nhds ⟨hpt_not_Vimg, (CompleteErdosInfinity.ofErdos_ne_point a).symm⟩)
        Set.sdiff_subset
    obtain ⟨r, hrpos, hball⟩ := Metric.mem_nhds_iff.1 hVimg_nhds
    let K : Set CompleteErdosSpace := (CompleteErdosInfinity.ofErdos ⁻¹' (Subtype.val '' V)) ∩ W
    have hKopen : IsOpen K :=
      (hVimg_open.preimage CompleteErdosInfinity.continuous_ofErdos).inter hWcl.isOpen
    have hKclosed : IsClosed K := by
      rw [← closure_subset_iff_isClosed]
      intro z hz
      have hzW : z ∈ W := hWcl.isClosed.closure_eq ▸ closure_mono inter_subset_right hz
      have hza : z ≠ a := fun h ↦ haW (h ▸ hzW)
      have hz_neq : CompleteErdosInfinity.ofErdos z ≠ q := fun h ↦
        hza (CompleteErdosInfinity.ofErdos_injective h)
      have hz_clV : CompleteErdosInfinity.ofErdos z ∈ closure (Subtype.val '' V) := by
        have hsub : CompleteErdosInfinity.ofErdos '' K ⊆ Subtype.val '' V := by
          rintro _ ⟨w, ⟨hwV, _⟩, rfl⟩; exact hwV
        exact closure_mono hsub
          (image_closure_subset_closure_image CompleteErdosInfinity.continuous_ofErdos
            (mem_image_of_mem _ hz))
      have hz_inV : (⟨CompleteErdosInfinity.ofErdos z, hz_neq⟩ : ({q}ᶜ : Set CompleteErdosInfinity))
          ∈ V := by
        rw [← hV.isClosed.closure_eq]
        rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
        exact hz_clV
      exact ⟨⟨⟨CompleteErdosInfinity.ofErdos z, hz_neq⟩, hz_inV, rfl⟩, hzW⟩
    have hKclopen : IsClopen K := ⟨hKclosed, hKopen⟩
    have hKne : K.Nonempty := ⟨x, ⟨⟨y, hyV, hxEq.symm⟩, hxW⟩⟩
    apply CompleteErdosSpace.not_clopen_bounded hKclopen hKne r⁻¹
    intro z hzK
    have hd : r ≤ dist (CompleteErdosInfinity.ofErdos z) CompleteErdosInfinity.point := by
      by_contra hlt
      exact (hball (lt_of_not_ge hlt)) hzK.1
    rw [CompleteErdosInfinity.dist_ofErdos_point] at hd
    have hi := (inv_le_inv₀ (NormInfinity.height_pos z.val) hrpos).2 hd
    have hb : 1 + ‖z.val‖ ≤ r⁻¹ := by simpa [NormInfinity.height] using hi
    change ‖z.val‖ ≤ r⁻¹
    linarith
  by_cases hpt : pt ∈ U
  · right
    have he := hempty Uᶜ hU.compl (by simpa using hpt)
    exact compl_empty_iff.1 he
  · exact Or.inl (hempty U hU hpt)

/-- The complete Erdős dispersion-point space is not homogeneous: deleting its apex leaves a
totally disconnected nontrivial space, while deleting any other point leaves a connected space. -/
theorem completeErdosDispersion_not_homogeneous : ¬HomogeneousSpace CompleteErdosInfinity := by
  intro ⟨hhom⟩
  let q := CompleteErdosInfinity.ofErdos 0
  obtain ⟨h, hh⟩ := hhom CompleteErdosInfinity.point q
  have himg : h '' ({CompleteErdosInfinity.point}ᶜ : Set CompleteErdosInfinity) =
      ({q}ᶜ : Set CompleteErdosInfinity) := by
    rw [image_compl_eq h.bijective, image_singleton, hh]
  have hconn : IsPreconnected ({CompleteErdosInfinity.point}ᶜ : Set CompleteErdosInfinity) := by
    have hpre : h.symm '' ({q}ᶜ : Set CompleteErdosInfinity) =
        ({CompleteErdosInfinity.point}ᶜ : Set CompleteErdosInfinity) := by
      rw [← himg, ← image_comp]
      simp
    rw [← hpre]
    exact (isPreconnected_compl_ofErdos 0).image h.symm h.symm.continuous.continuousOn
  have hsub := CompleteErdosInfinity.isTotallyDisconnected_compl_point _ Subset.rfl hconn
  let x₁ : CompleteErdosSpace := ⟨lp.single 2 0 1, fun n ↦ by
    rw [lp.coeFn_single]
    by_cases hn : n = 0
    · subst hn; simp only [Pi.single_eq_same]; exact Or.inr ⟨0, by norm_num⟩
    · simp only [Pi.single_eq_of_ne hn]; exact Or.inl rfl⟩
  have hne : CompleteErdosInfinity.ofErdos 0 ≠ CompleteErdosInfinity.ofErdos x₁ := by
    intro hEq
    have h0 := congrArg (fun x : CompleteErdosSpace ↦ x.val 0)
      (CompleteErdosInfinity.ofErdos_injective hEq)
    change (0 : ℝ) = x₁.val 0 at h0
    simp [x₁] at h0
  exact hne (hsub (CompleteErdosInfinity.ofErdos_ne_point 0)
    (CompleteErdosInfinity.ofErdos_ne_point x₁))

/-- The two-point Erdős dispersion double has covering dimension at most `1`. -/
theorem dispersionDouble_dimAtMostOne : DimAtMostOneSpace DispersionDouble.Space := by
  have _ : HasSmallInductiveDimensionLE CompleteErdosSpace 1 :=
    CompleteErdosSpace.isometry_inclusion.isEmbedding.isInducing.hasSmallInductiveDimensionLT
      ErdosSpace.smallInductiveDimensionLE_one
  have e : {z : CompleteErdosInfinity // z ≠ CompleteErdosInfinity.point} ≃ₜ
      CompleteErdosSpace :=
    { toFun := CompleteErdosInfinity.punctureRecover
      invFun := fun x ↦ ⟨CompleteErdosInfinity.ofErdos x, CompleteErdosInfinity.ofErdos_ne_point x⟩
      left_inv := fun z ↦ Subtype.ext (CompleteErdosInfinity.ofErdos_punctureRecover z)
      right_inv := fun x ↦ Subtype.ext (NormInfinity.recover_embed x.val)
      continuous_toFun := CompleteErdosInfinity.continuous_punctureRecover
      continuous_invFun := CompleteErdosInfinity.continuous_ofErdos.subtype_mk _ }
  have _ : HasSmallInductiveDimensionLE
      {z : CompleteErdosInfinity // z ≠ CompleteErdosInfinity.point} 1 :=
    e.isEmbedding.isInducing.hasSmallInductiveDimensionLT inferInstance
  obtain ⟨S₁, S₂, hScov, hS1, hS2⟩ :=
    exists_two_zeroDimensional_cover_insert_point CompleteErdosInfinity.point
      (exists_two_zeroDimensional_cover_of_ind_le_one (X := {z : CompleteErdosInfinity //
        z ≠ CompleteErdosInfinity.point}))
  let eU := DispersionDouble.isClosedEmbedding_upper.isEmbedding.toHomeomorph
  let eL := DispersionDouble.isClosedEmbedding_lower.isEmbedding.toHomeomorph
  have hcovU : (eU '' S₁) ∪ (eU '' S₂) = univ := by
    rw [← image_union, hScov, image_univ, eU.surjective.range_eq]
  have hcovL : (eL '' S₁) ∪ (eL '' S₂) = univ := by
    rw [← image_union, hScov, image_univ, eL.surjective.range_eq]
  have hzd_img : ∀ {Y : Type} [TopologicalSpace Y] (f : CompleteErdosInfinity ≃ₜ Y)
      (T : Set CompleteErdosInfinity), ZeroDimensionalSpace T → ZeroDimensionalSpace (f '' T) := by
    intro Y _ f T _
    have hmem : ∀ y : (f '' T : Set Y), f.symm y.val ∈ T := fun y ↦ by
      rcases y.property with ⟨x, hx, hxy⟩; simpa [← hxy] using hx
    let ef : T ≃ₜ (f '' T) :=
      { toFun := fun x ↦ ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
        invFun := fun y ↦ ⟨f.symm y.val, hmem y⟩
        left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.val)
        continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk hmem }
    exact (Homeomorph.zeroDimensionalSpace_iff ef).1 inferInstance
  obtain ⟨D₁, D₂, hDcov, hD1, hD2⟩ :=
    exists_two_zeroDimensional_cover_union_two_isClosed
      DispersionDouble.isClosedEmbedding_lower.isClosed_range
      DispersionDouble.range_upper_union_range_lower
      ⟨eU '' S₁, eU '' S₂, hcovU, hzd_img eU S₁ hS1, hzd_img eU S₂ hS2⟩
      ⟨eL '' S₁, eL '' S₂, hcovL, hzd_img eL S₁ hS1, hzd_img eL S₂ hS2⟩
  exact dimAtMostOne_of_union_two_zeroDimensional D₁ D₂ hDcov

/-- The two-point Erdős dispersion double is nowhere locally compact. -/
theorem dispersionDouble_nowhereLocallyCompact :
    NowhereLocallyCompactSpace DispersionDouble.Space := by
  by_contra hnlc
  have _ : PunctiformSpace DispersionDouble.Space := biconnected_t2_punctiform
  have hsub : Subsingleton DispersionDouble.Space :=
    connected_t2_punctiform_not_nowhereLocallyCompact_subsingleton hnlc
  exact DispersionDouble.join_ne_apex
    (DispersionDouble.upper_injective (hsub.elim (DispersionDouble.upper DispersionDouble.join)
      DispersionDouble.point))

/-- The two-point Erdős dispersion double is not rigid (swapping the upper and lower copies is a
nontrivial autohomeomorphism). -/
theorem dispersionDouble_not_rigid : ¬RigidSpace DispersionDouble.Space := by
  intro ⟨hrig⟩
  have hflip_mem : ∀ z : DispersionDouble.Space,
      (z.val.1, -z.val.2) ∈ DispersionDouble.carrier := by
    intro z
    rcases z.property with h | h
    · exact Or.inr (by dsimp; rw [h])
    · exact Or.inl (by dsimp; rw [h, neg_neg])
  let flip : DispersionDouble.Space ≃ₜ DispersionDouble.Space :=
    { toFun := fun z ↦ ⟨(z.val.1, -z.val.2), hflip_mem z⟩
      invFun := fun z ↦ ⟨(z.val.1, -z.val.2), hflip_mem z⟩
      left_inv := fun z ↦ Subtype.ext (Prod.ext rfl (neg_neg _))
      right_inv := fun z ↦ Subtype.ext (Prod.ext rfl (neg_neg _))
      continuous_toFun :=
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.comp continuous_subtype_val).neg).subtype_mk hflip_mem
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.comp continuous_subtype_val).neg).subtype_mk hflip_mem }
  let x₁ : CompleteErdosSpace := ⟨lp.single 2 0 1, fun n ↦ by
    rw [lp.coeFn_single]
    by_cases hn : n = 0
    · subst hn; simp only [Pi.single_eq_same]; exact Or.inr ⟨0, by norm_num⟩
    · simp only [Pi.single_eq_of_ne hn]; exact Or.inl rfl⟩
  let s₁ : DispersionDouble.Seed := CompleteErdosInfinity.ofErdos x₁
  have hs₁_ne_apex : s₁ ≠ DispersionDouble.apex := CompleteErdosInfinity.ofErdos_ne_point x₁
  have hs₁_ne_join : s₁ ≠ DispersionDouble.join := fun h ↦ by
    have h0 := congrArg (fun x : CompleteErdosSpace ↦ x.val 0)
      (CompleteErdosInfinity.ofErdos_injective h)
    change x₁.val 0 = (0 : ℝ) at h0
    simp [x₁] at h0
  have hdisp_ne : DispersionDouble.displacement s₁ ≠ 0 := by
    rw [ne_eq, DispersionDouble.displacement_eq_zero_iff]
    rintro (h | h)
    · exact hs₁_ne_apex h
    · exact hs₁_ne_join h
  have hfix : flip (DispersionDouble.upper s₁) = DispersionDouble.upper s₁ := by
    rw [hrig flip]; rfl
  have h2 := congrArg (fun z : DispersionDouble.Space ↦ z.val.2) hfix
  change -DispersionDouble.displacement s₁ = DispersionDouble.displacement s₁ at h2
  exact hdisp_ne (by linarith)

/-- The two-point Erdős dispersion double does not embed into `ℝ`. -/
theorem dispersionDouble_not_embeddableInRealLine :
    ¬EmbeddableInRealLine DispersionDouble.Space := by
  intro _
  have _ : PunctiformSpace DispersionDouble.Space := biconnected_t2_punctiform
  have _ : ZeroDimensionalSpace DispersionDouble.Space :=
    embeddableInRealLine_punctiform_zeroDimensional
  have _ : TotallySeparatedSpace DispersionDouble.Space := inferInstance
  have hsub : Subsingleton DispersionDouble.Space :=
    subsingleton_of_preconnected_totallyDisconnected
  exact DispersionDouble.join_ne_apex
    (DispersionDouble.upper_injective (hsub.elim (DispersionDouble.upper DispersionDouble.join)
      DispersionDouble.point))

/-- The two-point Erdős dispersion double is not homogeneous: deleting its common apex leaves a
totally disconnected nontrivial space, while deleting `upper join` leaves a connected space. -/
theorem dispersionDouble_not_homogeneous : ¬HomogeneousSpace DispersionDouble.Space := by
  intro ⟨hhom⟩
  let j := DispersionDouble.upper DispersionDouble.join
  obtain ⟨h, hh⟩ := hhom DispersionDouble.point j
  have hj_compl : ({j}ᶜ : Set DispersionDouble.Space) =
      (DispersionDouble.upper '' ({DispersionDouble.join}ᶜ : Set DispersionDouble.Seed)) ∪
      (DispersionDouble.lower '' ({DispersionDouble.join}ᶜ : Set DispersionDouble.Seed)) := by
    ext z
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_image]
    constructor
    · intro hzj
      rcases DispersionDouble.eq_upper_or_lower z with hz | hz
      · refine Or.inl ⟨DispersionDouble.projection z, fun hEq ↦ hzj ?_, hz.symm⟩
        rw [hz, hEq]
      · refine Or.inr ⟨DispersionDouble.projection z, fun hEq ↦ hzj ?_, hz.symm⟩
        rw [hz, hEq, DispersionDouble.lower_join]
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact fun hEq ↦ hx (DispersionDouble.upper_injective hEq)
      · exact fun hEq ↦ hx (DispersionDouble.lower_injective (hEq.trans
          DispersionDouble.lower_join.symm))
  have hseed_conn : IsPreconnected ({DispersionDouble.join}ᶜ : Set DispersionDouble.Seed) :=
    isPreconnected_compl_ofErdos 0
  have hj_conn : IsPreconnected ({j}ᶜ : Set DispersionDouble.Space) := by
    rw [hj_compl]
    exact (hseed_conn.image DispersionDouble.upper
      DispersionDouble.continuous_upper.continuousOn).union DispersionDouble.point
      ⟨DispersionDouble.apex, DispersionDouble.join_ne_apex.symm, rfl⟩
      ⟨DispersionDouble.apex, DispersionDouble.join_ne_apex.symm, DispersionDouble.lower_apex⟩
      (hseed_conn.image DispersionDouble.lower DispersionDouble.continuous_lower.continuousOn)
  have himg : h '' ({DispersionDouble.point}ᶜ : Set DispersionDouble.Space) =
      ({j}ᶜ : Set DispersionDouble.Space) := by
    rw [image_compl_eq h.bijective, image_singleton, hh]
  have hpt_conn : IsPreconnected ({DispersionDouble.point}ᶜ : Set DispersionDouble.Space) := by
    have hpre : h.symm '' ({j}ᶜ : Set DispersionDouble.Space) =
        ({DispersionDouble.point}ᶜ : Set DispersionDouble.Space) := by
      rw [← himg, ← image_comp]; simp
    rw [← hpre]
    exact hj_conn.image h.symm h.symm.continuous.continuousOn
  have hsub := DispersionDouble.isTotallyDisconnected_compl_point _ Subset.rfl hpt_conn
  let x₁ : CompleteErdosSpace := ⟨lp.single 2 0 1, fun n ↦ by
    rw [lp.coeFn_single]
    by_cases hn : n = 0
    · subst hn; simp only [Pi.single_eq_same]; exact Or.inr ⟨0, by norm_num⟩
    · simp only [Pi.single_eq_of_ne hn]; exact Or.inl rfl⟩
  have hne : DispersionDouble.upper (CompleteErdosInfinity.ofErdos 0) ≠
      DispersionDouble.upper (CompleteErdosInfinity.ofErdos x₁) := by
    intro hEq
    have h0 := congrArg (fun x : CompleteErdosSpace ↦ x.val 0)
      (CompleteErdosInfinity.ofErdos_injective (DispersionDouble.upper_injective hEq))
    change (0 : ℝ) = x₁.val 0 at h0
    simp [x₁] at h0
  exact hne (hsub
    (fun hEq ↦ CompleteErdosInfinity.ofErdos_ne_point 0 (DispersionDouble.upper_injective hEq))
    (fun hEq ↦ CompleteErdosInfinity.ofErdos_ne_point x₁ (DispersionDouble.upper_injective hEq)))

/-! ### 5C. The infinite broom -/

/-- The infinite broom does not have the fixed-point property: projecting onto the half-open base
interval `(1/2, 1] × {0}` via `h(x, y) = min 1 ((x + 1/2)/2 + max (1/2 - x) 0 + y)` moves every
point strictly off itself. -/
theorem infiniteBroom_not_fixedPointProperty : ¬FixedPointProperty InfiniteBroom := by
  intro ⟨hfpp⟩
  let h : InfiniteBroom → ℝ := fun p ↦
    min 1 ((p.val.1 + 1 / 2) / 2 + max (1 / 2 - p.val.1) 0 + p.val.2)
  have hh_cont : Continuous h := by
    dsimp only [h]
    fun_prop
  have hh_mem : ∀ p : InfiniteBroom, (h p, (0 : ℝ)) ∈ Broom.infiniteBroom := by
    intro p
    refine Or.inr ⟨⟨?_, min_le_left _ _⟩, rfl⟩
    refine lt_min (by norm_num) ?_
    rcases p.property with hp_br | ⟨⟨hp1, _⟩, hp2⟩
    · obtain ⟨n, ⟨hx0, _⟩, hy⟩ := Broom.mem_bristles.1 hp_br
      have hslope_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rcases lt_or_ge p.val.1 (1 / 2) with hlt | hge
      · have hmax : max (1 / 2 - p.val.1) 0 = 1 / 2 - p.val.1 := max_eq_left (by linarith)
        have hy0 : 0 ≤ p.val.2 := hy ▸ mul_nonneg hx0 hslope_pos.le
        linarith
      · have hypos : 0 < p.val.2 := hy ▸ mul_pos (by linarith) hslope_pos
        have hmax : 0 ≤ max (1 / 2 - p.val.1) 0 := le_max_right _ _
        linarith
    · have hp2' : p.val.2 = 0 := hp2
      have hmax : 0 ≤ max (1 / 2 - p.val.1) 0 := le_max_right _ _
      linarith
  let f : C(InfiniteBroom, InfiniteBroom) :=
    { toFun := fun p ↦ ⟨(h p, 0), hh_mem p⟩
      continuous_toFun := (hh_cont.prodMk continuous_const).subtype_mk _ }
  obtain ⟨p, hp⟩ := hfpp f f.continuous
  have hp1 : h p = p.val.1 := congrArg (fun q : InfiniteBroom ↦ q.val.1) hp
  have hp2 : (0 : ℝ) = p.val.2 := congrArg (fun q : InfiniteBroom ↦ q.val.2) hp
  have hxgt : (1 / 2 : ℝ) < p.val.1 := by
    rcases (hh_mem p) with hbr | ⟨⟨h1, _⟩, _⟩
    · have := Broom.fst_eq_zero_of_mem_bristles hbr rfl
      have hgt : (1 / 2 : ℝ) < h p := by
        rcases p.property with hp_br | ⟨⟨hp1', _⟩, _⟩
        · obtain ⟨n, ⟨hx0, _⟩, hy⟩ := Broom.mem_bristles.1 hp_br
          have hslope_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hx0' : p.val.1 = 0 := Broom.fst_eq_zero_of_mem_bristles hp_br hp2.symm
          have hmax : max (1 / 2 - p.val.1) 0 = 1 / 2 := by rw [hx0']; norm_num
          change (1 / 2 : ℝ) < min 1 _
          refine lt_min (by norm_num) (by linarith)
        · have hmax : 0 ≤ max (1 / 2 - p.val.1) 0 := le_max_right _ _
          change (1 / 2 : ℝ) < min 1 _
          refine lt_min (by norm_num) (by linarith)
      linarith
    · linarith
  have hmax0 : max (1 / 2 - p.val.1) 0 = 0 := max_eq_right (by linarith)
  have hle : h p ≤ (p.val.1 + 1 / 2) / 2 := by
    calc h p ≤ (p.val.1 + 1 / 2) / 2 + max (1 / 2 - p.val.1) 0 + p.val.2 := min_le_right _ _
      _ = (p.val.1 + 1 / 2) / 2 := by rw [hmax0, ← hp2]; ring
  linarith

/-- The infinite broom is not contractible, because it is not path-connected. -/
theorem infiniteBroom_not_contractible : ¬ContractibleSpace InfiniteBroom := fun _ ↦
  InfiniteBroom.not_pathPreconnectedSpace (inferInstance : PathPreconnectedSpace InfiniteBroom)

/-! ### 5D. The extended topologist's sine curve -/

/-- On the open interval `((5π/2)⁻¹, (π/2)⁻¹)`, `sin x⁻¹` is strictly less than `1`. -/
private theorem sin_inv_lt_one_between {x : ℝ}
    (hx : x ∈ Ioo (Real.pi / 2 + 2 * Real.pi)⁻¹ (Real.pi / 2)⁻¹) : Real.sin x⁻¹ < 1 := by
  have hx₁pos : 0 < (Real.pi / 2 + 2 * Real.pi)⁻¹ := inv_pos.2 (by linarith [Real.pi_pos])
  have hxpos : 0 < x := hx₁pos.trans hx.1
  have hinv1 : Real.pi / 2 < x⁻¹ := by simpa using inv_strictAnti₀ hxpos hx.2
  have hinv2 : x⁻¹ < Real.pi / 2 + 2 * Real.pi := by simpa using inv_strictAnti₀ hx₁pos hx.1
  have hne : Real.sin x⁻¹ ≠ 1 := by
    intro heq
    have hcos : Real.cos (x⁻¹ - Real.pi / 2) = 1 := by
      rw [Real.cos_sub_pi_div_two]; exact heq
    rw [Real.cos_eq_one_iff] at hcos
    obtain ⟨k, hk⟩ := hcos
    have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
    have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  exact lt_of_le_of_ne (Real.sin_le_one _) hne

/-- The extended topologist's sine curve retracts onto the unit circle `Circle`: the top segment
and the graph over `[1/(5π/2), 1/(π/2)]` form a topological circle onto which the rest collapses. -/
private theorem extendedSineCurve_exists_circle_retract :
    ∃ (i : C(Circle, ExtendedTopologistsSineCurve)) (r : C(ExtendedTopologistsSineCurve, Circle)),
      ∀ z, r (i z) = z := by
  classical
  let x₀ : ℝ := (Real.pi / 2)⁻¹
  let x₁ : ℝ := (Real.pi / 2 + 2 * Real.pi)⁻¹
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hx₁pos : 0 < x₁ := inv_pos.2 (by linarith)
  have hx₁lt : x₁ < x₀ := inv_strictAnti₀ (by linarith) (by linarith)
  have hx₀le : x₀ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; linarith
  have hsin_x₀ : Real.sin x₀⁻¹ = 1 := by simp [x₀, Real.sin_pi_div_two]
  have hsin_x₁ : Real.sin x₁⁻¹ = 1 := by simp [x₁, Real.sin_add_two_pi, Real.sin_pi_div_two]
  let τ : ℝ → ℝ := fun x ↦ max 0 (min 1 ((x - x₁) / (x₀ - x₁)))
  have hτ_cont : Continuous τ := by dsimp only [τ]; fun_prop
  have hτ_le_x₁ : ∀ x ≤ x₁, τ x = 0 := fun x hx ↦ by
    have hdiv : (x - x₁) / (x₀ - x₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp only [τ, min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]
  have hτ_ge_x₀ : ∀ x ≥ x₀, τ x = 1 := fun x hx ↦ by
    have hdiv : 1 ≤ (x - x₁) / (x₀ - x₁) :=
      (one_le_div (by linarith : 0 < x₀ - x₁)).2 (by linarith)
    simp only [τ, min_eq_left hdiv, max_eq_right zero_le_one]
  let Ftop : Set ExtendedTopologistsSineCurve := {p | p.val.2 = 1}
  let Fbot : Set ExtendedTopologistsSineCurve := {p | p.val ∈ SineCurves.closedSineCurve}
  have hFtop_cl : IsClosed Ftop :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hFbot_cl : IsClosed Fbot :=
    SineCurves.isClosed_closedSineCurve.preimage continuous_subtype_val
  have hFcov : Ftop ∪ Fbot = univ := eq_univ_of_forall fun p ↦ by
    rcases p.property with h | ⟨_, h2⟩
    · exact Or.inr h
    · exact Or.inl h2
  let rTop : ExtendedTopologistsSineCurve → Circle := fun p ↦ Circle.exp (Real.pi * τ p.val.1)
  let rBot : ExtendedTopologistsSineCurve → Circle := fun p ↦ Circle.exp (-Real.pi * τ p.val.1)
  have hrTop_cont : Continuous rTop :=
    Circle.exp.continuous.comp (continuous_const.mul
      (hτ_cont.comp (continuous_fst.comp continuous_subtype_val)))
  have hrBot_cont : Continuous rBot :=
    Circle.exp.continuous.comp (continuous_const.mul
      (hτ_cont.comp (continuous_fst.comp continuous_subtype_val)))
  have hagree_r : ∀ p ∈ Ftop ∩ Fbot, rTop p = rBot p := by
    rintro p ⟨hp2, hpcl⟩
    have hcases : p.val.1 ≤ x₁ ∨ x₀ ≤ p.val.1 := by
      rcases hpcl with hpgr | ⟨hp1, _⟩
      · obtain ⟨_, hp2gr⟩ := SineCurves.of_mem_graph hpgr
        by_contra hnot
        push Not at hnot
        have hlt := sin_inv_lt_one_between hnot
        rw [← hp2gr, hp2] at hlt
        exact lt_irrefl 1 hlt
      · left; have hp1' : p.val.1 = 0 := hp1; linarith
    rcases hcases with hle | hge
    · simp [rTop, rBot, hτ_le_x₁ _ hle]
    · simp only [rTop, rBot, hτ_ge_x₀ _ hge, mul_one]
      apply Circle.ext
      simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  let rFun : ExtendedTopologistsSineCurve → Circle := fun p ↦ if p ∈ Ftop then rTop p else rBot p
  have hr_cont : Continuous rFun := by
    rw [continuous_iff_isClosed]
    intro C hCc
    have hpre : rFun ⁻¹' C = (Ftop ∩ rTop ⁻¹' C) ∪ (Fbot ∩ rBot ⁻¹' C) := by
      ext p
      simp only [mem_preimage, mem_union, mem_inter_iff, rFun]
      by_cases hT : p ∈ Ftop
      · simp only [hT, ↓reduceIte, true_and]
        exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨hB, h⟩ ↦ by rwa [hagree_r p ⟨hT, hB⟩]⟩
      · have hB : p ∈ Fbot := (show p ∈ Ftop ∪ Fbot by rw [hFcov]; trivial).resolve_left hT
        simp only [hT, ↓reduceIte, false_and, false_or, hB, true_and]
    rw [hpre]
    exact (hFtop_cl.inter (hCc.preimage hrTop_cont)).union
      (hFbot_cl.inter (hCc.preimage hrBot_cont))
  let xC : Circle → ℝ := fun z ↦ x₁ + (Real.arccos (z : ℂ).re / Real.pi) * (x₀ - x₁)
  have hxC_cont : Continuous xC := by dsimp only [xC]; fun_prop
  have hxC_mem : ∀ z : Circle, xC z ∈ Icc x₁ x₀ := fun z ↦ by
    have h0 : 0 ≤ Real.arccos (z : ℂ).re / Real.pi :=
      div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    have h1 : Real.arccos (z : ℂ).re / Real.pi ≤ 1 :=
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)
    constructor <;> dsimp only [xC] <;> nlinarith
  have hxC_pos : ∀ z : Circle, 0 < xC z := fun z ↦ hx₁pos.trans_le (hxC_mem z).1
  let iTop : Circle → ExtendedTopologistsSineCurve := fun z ↦
    ⟨(xC z, 1), Or.inr ⟨⟨(hxC_pos z).le, (hxC_mem z).2.trans hx₀le⟩, rfl⟩⟩
  let iBot : Circle → ExtendedTopologistsSineCurve := fun z ↦
    ⟨(xC z, Real.sin (xC z)⁻¹), Or.inl (Or.inl (SineCurves.mk_mem_graph
      ⟨hxC_pos z, (hxC_mem z).2.trans hx₀le⟩))⟩
  have hiTop_cont : Continuous iTop := (hxC_cont.prodMk continuous_const).subtype_mk _
  have hiBot_cont : Continuous iBot :=
    (hxC_cont.prodMk (Real.continuous_sin.comp
      (hxC_cont.inv₀ fun z ↦ (hxC_pos z).ne'))).subtype_mk _
  let Ctop : Set Circle := {z | 0 ≤ (z : ℂ).im}
  let Cbot : Set Circle := {z | (z : ℂ).im ≤ 0}
  have hCtop_cl : IsClosed Ctop :=
    isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)
  have hCbot_cl : IsClosed Cbot :=
    isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const
  have hagree_i : ∀ z ∈ Ctop ∩ Cbot, iTop z = iBot z := by
    rintro z ⟨h1, h2⟩
    rcases DyadicSolenoid.eq_one_or_neg_one_of_im_zero (le_antisymm h2 h1) with rfl | rfl
    · apply Subtype.ext; apply Prod.ext
      · rfl
      · change (1 : ℝ) = Real.sin (xC 1)⁻¹
        have hx1 : xC 1 = x₁ := by simp [xC]
        rw [hx1, hsin_x₁]
    · apply Subtype.ext; apply Prod.ext
      · rfl
      · change (1 : ℝ) = Real.sin (xC (-1))⁻¹
        have hx0 : xC (-1) = x₀ := by simp [xC, Real.arccos_neg_one]
        rw [hx0, hsin_x₀]
  let iFun : Circle → ExtendedTopologistsSineCurve := fun z ↦ if z ∈ Ctop then iTop z else iBot z
  have hi_cont : Continuous iFun := by
    rw [continuous_iff_isClosed]
    intro C hCc
    have hpre : iFun ⁻¹' C = (Ctop ∩ iTop ⁻¹' C) ∪ (Cbot ∩ iBot ⁻¹' C) := by
      ext z
      simp only [mem_preimage, mem_union, mem_inter_iff, iFun]
      by_cases hT : z ∈ Ctop
      · simp only [hT, ↓reduceIte, true_and]
        exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨hB, h⟩ ↦ by rwa [hagree_i z ⟨hT, hB⟩]⟩
      · have hB : z ∈ Cbot := le_of_not_ge (show ¬(0 ≤ (z : ℂ).im) from hT)
        simp only [hT, ↓reduceIte, false_and, false_or, hB, true_and]
    rw [hpre]
    exact (hCtop_cl.inter (hCc.preimage hiTop_cont)).union
      (hCbot_cl.inter (hCc.preimage hiBot_cont))
  refine ⟨⟨iFun, hi_cont⟩, ⟨rFun, hr_cont⟩, fun z ↦ ?_⟩
  have hτxC : τ (xC z) = Real.arccos (z : ℂ).re / Real.pi := by
    have h0 : 0 ≤ Real.arccos (z : ℂ).re / Real.pi :=
      div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    have h1 : Real.arccos (z : ℂ).re / Real.pi ≤ 1 :=
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)
    have hsub : (xC z - x₁) / (x₀ - x₁) = Real.arccos (z : ℂ).re / Real.pi := by
      dsimp only [xC]
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (by linarith : x₀ - x₁ ≠ 0)]
    simp only [τ, hsub, min_eq_right h1, max_eq_right h0]
  have hre_mem : (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := by
    have hns := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hns
    exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (z : ℂ).im]))
  have hsqrt : √(1 - (z : ℂ).re ^ 2) = |(z : ℂ).im| := by
    have hns := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hns
    rw [show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by nlinarith, Real.sqrt_sq_eq_abs]
  change rFun (iFun z) = z
  by_cases hT : z ∈ Ctop
  · have hT' : 0 ≤ (z : ℂ).im := hT
    have hiT : iFun z = iTop z := by simp only [iFun, hT, ↓reduceIte]
    have hrT : rFun (iTop z) = rTop (iTop z) := by
      have hmem : iTop z ∈ Ftop := rfl
      simp only [rFun, hmem, ↓reduceIte]
    rw [hiT, hrT]
    apply Circle.ext
    change ((Circle.exp (Real.pi * τ (xC z)) : Circle) : ℂ) = (z : ℂ)
    rw [hτxC, mul_div_cancel₀ _ Real.pi_pos.ne', Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos hre_mem.1 hre_mem.2]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arccos, hsqrt, abs_of_nonneg hT']
  · have hB : (z : ℂ).im < 0 := lt_of_not_ge (show ¬(0 ≤ (z : ℂ).im) from hT)
    have hiB : iFun z = iBot z := by simp only [iFun, hT, ↓reduceIte]
    have hrB : rFun (iBot z) = rBot (iBot z) := by
      by_cases htop : iBot z ∈ Ftop
      · simp only [rFun, htop, ↓reduceIte]
        exact hagree_r (iBot z) ⟨htop, Or.inl (SineCurves.mk_mem_graph
          ⟨hxC_pos z, (hxC_mem z).2.trans hx₀le⟩)⟩
      · simp only [rFun, htop, ↓reduceIte]
    rw [hiB, hrB]
    apply Circle.ext
    change ((Circle.exp (-Real.pi * τ (xC z)) : Circle) : ℂ) = (z : ℂ)
    rw [hτxC, neg_mul, mul_div_cancel₀ _ Real.pi_pos.ne', Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arccos hre_mem.1 hre_mem.2]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arccos, hsqrt, abs_of_neg hB,
        neg_neg]

/-- The extended topologist's sine curve is not contractible, because it retracts onto `Circle`. -/
theorem extendedSineCurve_not_contractible : ¬ContractibleSpace ExtendedTopologistsSineCurve := by
  obtain ⟨i, r, hri⟩ := extendedSineCurve_exists_circle_retract
  intro _
  apply circle_not_contractible
  rw [contractible_iff_id_nullhomotopic]
  have hcomp : (r.comp ((ContinuousMap.id ExtendedTopologistsSineCurve).comp i)).Nullhomotopic :=
    ((id_nullhomotopic ExtendedTopologistsSineCurve).comp_left i).comp_right r
  have heq : r.comp ((ContinuousMap.id ExtendedTopologistsSineCurve).comp i) =
      ContinuousMap.id Circle := by
    ext z; exact congrArg Subtype.val (hri z)
  rwa [heq] at hcomp

/-- The extended topologist's sine curve does not have the fixed-point property, because it
retracts onto `Circle` (which admits the fixed-point-free antipodal map). -/
theorem extendedSineCurve_not_fixedPointProperty :
    ¬FixedPointProperty ExtendedTopologistsSineCurve := by
  obtain ⟨i, r, hri⟩ := extendedSineCurve_exists_circle_retract
  intro ⟨hfpp⟩
  let negC : C(Circle, Circle) := ⟨fun z ↦ -z, continuous_neg⟩
  let g := (i.comp negC).comp r
  obtain ⟨p, hp⟩ := hfpp g g.continuous
  have hEq : -(r p) = r p := by
    have := congrArg r hp
    change r (i (-r p)) = r p at this
    rwa [hri] at this
  have h1 : (-(r p) : ℂ) = (r p : ℂ) := congrArg Subtype.val hEq
  have hzero : (r p : ℂ) = 0 := by
    have : (r p : ℂ) + (r p : ℂ) = 0 := by linear_combination -h1
    exact (add_self_eq_zero.1 this)
  have hns := Circle.normSq_coe (r p)
  rw [hzero, map_zero] at hns
  norm_num at hns

/-! ### 5E. The Warsaw circle -/

/-- Every continuous map from a compact contractible metric space into `Circle` lifts continuously
to `ℝ` through `Circle.exp`. -/
private theorem exists_lift_circle_of_contractible {X : Type*} [MetricSpace X] [CompactSpace X]
    [ContractibleSpace X] (g : C(X, Circle)) :
    ∃ G : C(X, ℝ), ∀ x, Circle.exp (G x) = g x := by
  have hnull : g.Nullhomotopic := by
    have hid := id_nullhomotopic X
    have hcomp := hid.comp_right g
    have heq : g.comp (ContinuousMap.id X) = g := by ext x; rfl
    rwa [heq] at hcomp
  obtain ⟨c₀, ⟨H⟩⟩ := hnull
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective c₀
  have hHc : Continuous (fun p : unitInterval × X ↦ ((H p : Circle) : ℂ)) :=
    continuous_subtype_val.comp H.continuous
  have hunif : UniformContinuous (fun p : unitInterval × X ↦ ((H p : Circle) : ℂ)) :=
    CompactSpace.uniformContinuous_of_continuous hHc
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.1 hunif 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδpos
  let M : ℕ := N + 1
  have hMpos : (0 : ℝ) < M := by positivity
  let pt : ∀ k ≤ M, unitInterval := fun k hk ↦
    ⟨(k : ℝ) / (M : ℝ), div_nonneg (Nat.cast_nonneg k) hMpos.le,
      (div_le_one hMpos).2 (by exact_mod_cast hk)⟩
  have hstep_dist : ∀ k (hk : k < M) (x : X),
      dist ((H (pt k hk.le, x) : Circle) : ℂ) ((H (pt (k + 1) hk, x) : Circle) : ℂ) < 1 := by
    intro k hk x
    apply hδ
    have hd1 : dist (pt k hk.le) (pt (k + 1) hk) < δ := by
      change |(k : ℝ) / (M : ℝ) - ((k + 1 : ℕ) : ℝ) / (M : ℝ)| < δ
      have heq : (k : ℝ) / (M : ℝ) - ((k + 1 : ℕ) : ℝ) / (M : ℝ) = -(1 / (M : ℝ)) := by
        push_cast; ring
      rw [heq, abs_neg, abs_of_pos (by positivity)]
      simpa [M] using hN
    rw [Prod.dist_eq, dist_self]
    exact max_lt hd1 hδpos
  have hre_pos : ∀ k (hk : k < M) (x : X),
      0 < (((H (pt k hk.le, x) / H (pt (k + 1) hk, x) : Circle) : ℂ)).re := by
    intro k hk x
    let z₁ : Circle := H (pt k hk.le, x)
    let z₂ : Circle := H (pt (k + 1) hk, x)
    have hlt : ‖(z₁ : ℂ) - (z₂ : ℂ)‖ < 1 := by
      simpa [dist_eq_norm] using hstep_dist k hk x
    have hsq : ‖(z₁ : ℂ) - (z₂ : ℂ)‖ ^ 2 < 1 := by nlinarith [norm_nonneg ((z₁ : ℂ) - (z₂ : ℂ))]
    have h1 : Complex.normSq (z₁ : ℂ) = 1 := Circle.normSq_coe z₁
    have h2 : Complex.normSq (z₂ : ℂ) = 1 := Circle.normSq_coe z₂
    have hdiv : ((z₁ / z₂ : Circle) : ℂ) = (z₁ : ℂ) * starRingEnd ℂ (z₂ : ℂ) := by
      rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
    have hre : ((z₁ / z₂ : Circle) : ℂ).re =
        (z₁ : ℂ).re * (z₂ : ℂ).re + (z₁ : ℂ).im * (z₂ : ℂ).im := by
      rw [hdiv]
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hns : Complex.normSq ((z₁ : ℂ) - (z₂ : ℂ)) = ‖(z₁ : ℂ) - (z₂ : ℂ)‖ ^ 2 :=
      Complex.normSq_eq_norm_sq _
    rw [Complex.normSq_apply] at h1 h2 hns
    simp only [Complex.sub_re, Complex.sub_im] at hns
    nlinarith
  let term : Fin M → X → ℝ := fun k x ↦
    Complex.arg (((H (pt k.val k.isLt.le, x) / H (pt (k.val + 1) k.isLt, x) : Circle) : ℂ))
  have hterm_cont : ∀ k : Fin M, Continuous (term k) := by
    intro k
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    have hmap : Continuous fun y : X ↦
        (((H (pt k.val k.isLt.le, y) / H (pt (k.val + 1) k.isLt, y) : Circle) : ℂ)) :=
      continuous_subtype_val.comp
        ((H.continuous.comp (continuous_const.prodMk continuous_id)).div'
          (H.continuous.comp (continuous_const.prodMk continuous_id)))
    have hslit : (((H (pt k.val k.isLt.le, x) / H (pt (k.val + 1) k.isLt, x) : Circle) : ℂ)) ∈
        Complex.slitPlane := Or.inl (hre_pos k.val k.isLt x)
    exact ContinuousAt.comp
      (f := fun y : X ↦
        (((H (pt k.val k.isLt.le, y) / H (pt (k.val + 1) k.isLt, y) : Circle) : ℂ)))
      (Complex.continuousAt_arg hslit) hmap.continuousAt
  let Gfun : X → ℝ := fun x ↦ θ₀ + ∑ k : Fin M, term k x
  have hG_cont : Continuous Gfun := by
    dsimp only [Gfun]
    fun_prop
  refine ⟨⟨Gfun, hG_cont⟩, fun x ↦ ?_⟩
  have hterm_exp : ∀ k : Fin M,
      Circle.exp (term k x) = H (pt k.val k.isLt.le, x) / H (pt (k.val + 1) k.isLt, x) := by
    intro k
    let w : Circle := H (pt k.val k.isLt.le, x) / H (pt (k.val + 1) k.isLt, x)
    apply Circle.ext
    change Complex.exp (Complex.arg (w : ℂ) * Complex.I) = (w : ℂ)
    have hnorm : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
    have hpolar := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
    simpa [hnorm] using hpolar
  have hprod : ∀ m (hm : m ≤ M),
      Circle.exp (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.val < m), term k x) =
        H (pt 0 (Nat.zero_le M), x) / H (pt m hm, x) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hemp : Finset.univ.filter (fun k : Fin M ↦ k.val < 0) = ∅ := by
        ext k; simp
      rw [hemp, Finset.sum_empty, Circle.exp_zero, div_self']
    | succ m ih =>
      intro hm
      let km : Fin M := ⟨m, hm⟩
      have hins : Finset.univ.filter (fun k : Fin M ↦ k.val < m + 1) =
          insert km (Finset.univ.filter (fun k : Fin M ↦ k.val < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, km]
        omega
      have hnotmem : km ∉ Finset.univ.filter (fun k : Fin M ↦ k.val < m) := by
        simp [km]
      rw [hins, Finset.sum_insert hnotmem, Circle.exp_add, hterm_exp km, ih (Nat.le_of_succ_le hm)]
      change (H (pt m (Nat.le_of_succ_le hm), x) / H (pt (m + 1) hm, x)) *
          (H (pt 0 (Nat.zero_le M), x) / H (pt m (Nat.le_of_succ_le hm), x)) = _
      rw [mul_comm, div_mul_div_cancel]
  have hall : Finset.univ.filter (fun k : Fin M ↦ k.val < M) = Finset.univ := by
    ext k; simp
  have hpt0 : pt 0 (Nat.zero_le M) = 0 := Subtype.ext (by simp [pt])
  have hptM : pt M le_rfl = 1 := Subtype.ext (by simp [pt])
  change Circle.exp (θ₀ + ∑ k : Fin M, term k x) = g x
  rw [Circle.exp_add, hθ₀, ← hall, hprod M le_rfl, hpt0, hptM]
  have hH0 : H (0, x) = g x := H.map_zero_left x
  have hH1 : H (1, x) = c₀ := H.map_one_left x
  rw [hH0, hH1, mul_div_cancel]

/-- The Warsaw circle is not contractible: the map wrapping the closed sine curve around the upper
semicircle and the closing arc around the lower semicircle admits no continuous real lift. -/
theorem warsawCircle_not_contractible : ¬ContractibleSpace WarsawCircle := by
  classical
  intro _
  let _ : MetricSpace WarsawCircle := inferInstanceAs (MetricSpace (Subtype _))
  have hsin_pos : 0 < Real.sin 1 + 2 := by linarith [Real.neg_one_le_sin 1]
  let θarc : ℝ × ℝ → ℝ := fun p ↦
    (Real.pi / 3) * ((1 - p.1) * min (p.2 + 1) 0 - 2 * p.1 - p.1 * (p.2 + 2) / (Real.sin 1 + 2))
  have hθarc_cont : Continuous θarc := by dsimp only [θarc]; fun_prop
  let Fcl : Set WarsawCircle := {p | p.val ∈ SineCurves.closedSineCurve}
  let Farc : Set WarsawCircle := {p | p.val ∈ SineCurves.warsawArc}
  have hFcl_cl : IsClosed Fcl := SineCurves.isClosed_closedSineCurve.preimage continuous_subtype_val
  have hFarc_cl : IsClosed Farc := by
    have hwa : IsClosed SineCurves.warsawArc := by
      unfold SineCurves.warsawArc
      exact ((isClosed_singleton.prod isClosed_Icc).union
        (isClosed_Icc.prod isClosed_singleton)).union (isClosed_singleton.prod isClosed_Icc)
    exact hwa.preimage continuous_subtype_val
  have hFcov : Fcl ∪ Farc = univ := eq_univ_of_forall fun p ↦ p.property
  let gCl : WarsawCircle → Circle := fun p ↦ Circle.exp (Real.pi * p.val.1)
  let gArc : WarsawCircle → Circle := fun p ↦ Circle.exp (θarc p.val)
  have hgCl_cont : Continuous gCl :=
    Circle.exp.continuous.comp (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
  have hgArc_cont : Continuous gArc :=
    Circle.exp.continuous.comp (hθarc_cont.comp continuous_subtype_val)
  have hagree : ∀ p ∈ Fcl ∩ Farc, gCl p = gArc p := by
    rintro p ⟨hcl, harc⟩
    rcases hcl with hgr | ⟨hp1, hp2⟩
    · obtain ⟨⟨hx0, hx1⟩, hy⟩ := SineCurves.of_mem_graph hgr
      have hne0 : p.val.1 ≠ 0 := hx0.ne'
      have hy_gt : -2 < p.val.2 := by linarith [Real.neg_one_le_sin p.val.1⁻¹]
      rcases harc with (⟨h0, _⟩ | ⟨_, hm2⟩) | ⟨h1, _⟩
      · exact (hne0 h0).elim
      · have : p.val.2 = -2 := hm2
        linarith
      · have hx : p.val.1 = 1 := h1
        have hy1 : p.val.2 = Real.sin 1 := by simpa [hx] using hy
        have hθ : θarc p.val = -Real.pi := by
          dsimp only [θarc]
          rw [hx, hy1, sub_self, zero_mul, zero_sub, one_mul, div_self hsin_pos.ne']
          ring
        change Circle.exp (Real.pi * p.val.1) = Circle.exp (θarc p.val)
        rw [hx, mul_one, hθ]
        apply Circle.ext
        simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    · have hx : p.val.1 = 0 := hp1
      have hmin : min (p.val.2 + 1) 0 = 0 := min_eq_right (by linarith [hp2.1])
      have hθ : θarc p.val = 0 := by
        dsimp only [θarc]
        rw [hx, hmin]
        ring
      change Circle.exp (Real.pi * p.val.1) = Circle.exp (θarc p.val)
      rw [hx, mul_zero, hθ]
  let gFun : WarsawCircle → Circle := fun p ↦ if p ∈ Fcl then gCl p else gArc p
  have hg_cont : Continuous gFun := by
    rw [continuous_iff_isClosed]
    intro C hCc
    have hpre : gFun ⁻¹' C = (Fcl ∩ gCl ⁻¹' C) ∪ (Farc ∩ gArc ⁻¹' C) := by
      ext p
      simp only [mem_preimage, mem_union, mem_inter_iff, gFun]
      by_cases hC : p ∈ Fcl
      · simp only [hC, ↓reduceIte, true_and]
        exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨hA, h⟩ ↦ by rwa [hagree p ⟨hC, hA⟩]⟩
      · have hA : p ∈ Farc := (show p ∈ Fcl ∪ Farc by rw [hFcov]; trivial).resolve_left hC
        simp only [hC, ↓reduceIte, false_and, false_or, hA, true_and]
    rw [hpre]
    exact (hFcl_cl.inter (hCc.preimage hgCl_cont)).union (hFarc_cl.inter (hCc.preimage hgArc_cont))
  obtain ⟨G, hGlift⟩ := exists_lift_circle_of_contractible ⟨gFun, hg_cont⟩
  have hconst_of_exp : ∀ {S : Set WarsawCircle} (hSc : IsPreconnected S) (h : WarsawCircle → ℝ)
      (hh : Continuous h) (hexp : ∀ p ∈ S, Circle.exp (h p) = 1),
      ∀ a ∈ S, ∀ b ∈ S, h a = h b := by
    intro S hSc h hh hexp a ha b hb
    have hrange : h '' S ⊆ range fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi) := by
      rintro _ ⟨p, hpS, rfl⟩
      have h1 : Complex.exp ((h p : ℂ) * Complex.I) = 1 := congrArg Subtype.val (hexp p hpS)
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hreal : h p = (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simpa [Complex.mul_im, Complex.I_im, Complex.I_re] using him
      exact ⟨k, hreal.symm⟩
    have hconn : IsPreconnected (h '' S) := hSc.image h hh.continuousOn
    have hsub : (h '' S).Subsingleton := by
      intro u hu v hv
      by_contra huv
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · have hIcc : Icc u v ⊆ range fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi) :=
          (hconn.Icc_subset hu hv).trans hrange
        have hcnt : (Icc u v).Countable := (countable_range _).mono hIcc
        have hle := hcnt.le_aleph0
        rw [Cardinal.mk_Icc_real hlt] at hle
        exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
      · have hIcc : Icc v u ⊆ range fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi) :=
          (hconn.Icc_subset hv hu).trans hrange
        have hcnt : (Icc v u).Countable := (countable_range _).mono hIcc
        have hle := hcnt.le_aleph0
        rw [Cardinal.mk_Icc_real hlt] at hle
        exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
    exact hsub ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  let p₀ : WarsawCircle := ⟨(0, -1), Or.inl (Or.inr ⟨rfl, le_rfl, by norm_num⟩)⟩
  let p₁ : WarsawCircle := ⟨(1, Real.sin 1),
    Or.inl (Or.inl (by simpa using SineCurves.mk_mem_graph ⟨zero_lt_one, le_rfl⟩))⟩
  have hp₀_cl : p₀ ∈ Fcl := Or.inr ⟨rfl, le_rfl, by norm_num⟩
  have hp₁_cl : p₁ ∈ Fcl := Or.inl (by simpa using SineCurves.mk_mem_graph ⟨zero_lt_one, le_rfl⟩)
  have hp₀_arc : p₀ ∈ Farc := Or.inl (Or.inl ⟨rfl, by norm_num, by norm_num⟩)
  have hp₁_arc : p₁ ∈ Farc := Or.inr ⟨rfl, by linarith [Real.neg_one_le_sin 1], le_rfl⟩
  have hFcl_conn : IsPreconnected Fcl := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image (s := Fcl)]
    have himg : Subtype.val '' Fcl = SineCurves.closedSineCurve := by
      ext x
      simp only [Fcl, mem_image]
      exact ⟨fun ⟨p, hp, hEq⟩ ↦ hEq ▸ hp, fun hx ↦ ⟨⟨x, Or.inl hx⟩, hx, rfl⟩⟩
    rw [himg, ← SineCurves.closure_graph]
    exact SineCurves.isPathConnected_graph.isConnected.isPreconnected.closure
  have hFarc_conn : IsPreconnected Farc := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image (s := Farc)]
    have himg : Subtype.val '' Farc = SineCurves.warsawArc := by
      ext x
      simp only [Farc, mem_image]
      exact ⟨fun ⟨p, hp, hEq⟩ ↦ hEq ▸ hp, fun hx ↦ ⟨⟨x, Or.inr hx⟩, hx, rfl⟩⟩
    rw [himg]
    have h1 : IsPreconnected (({0} : Set ℝ) ×ˢ Icc (-2 : ℝ) 1) :=
      isPreconnected_singleton.prod isPreconnected_Icc
    have h2 : IsPreconnected (Icc (0 : ℝ) 1 ×ˢ ({-2} : Set ℝ)) :=
      isPreconnected_Icc.prod isPreconnected_singleton
    have h3 : IsPreconnected (({1} : Set ℝ) ×ˢ Icc (-2 : ℝ) (Real.sin 1)) :=
      isPreconnected_singleton.prod isPreconnected_Icc
    have h12 : IsPreconnected (({0} : Set ℝ) ×ˢ Icc (-2 : ℝ) 1 ∪
        Icc (0 : ℝ) 1 ×ˢ ({-2} : Set ℝ)) :=
      h1.union ((0 : ℝ), (-2 : ℝ)) ⟨rfl, le_rfl, by norm_num⟩ ⟨⟨le_rfl, zero_le_one⟩, rfl⟩ h2
    exact h12.union ((1 : ℝ), (-2 : ℝ))
      (Or.inr ⟨⟨zero_le_one, le_rfl⟩, rfl⟩) ⟨rfl, le_rfl, by linarith [Real.neg_one_le_sin 1]⟩ h3
  have heq_cl := hconst_of_exp hFcl_conn (fun p ↦ G p - Real.pi * p.val.1)
    (G.continuous.sub (continuous_const.mul (continuous_fst.comp continuous_subtype_val)))
    (fun p hp ↦ by
      rw [Circle.exp_sub, hGlift p]
      change gFun p / gCl p = 1
      simp only [gFun, hp, ↓reduceIte, div_self']) p₀ hp₀_cl p₁ hp₁_cl
  have heq_arc := hconst_of_exp hFarc_conn (fun p ↦ G p - θarc p.val)
    (G.continuous.sub (hθarc_cont.comp continuous_subtype_val))
    (fun p hp ↦ by
      rw [Circle.exp_sub, hGlift p]
      change gFun p / gArc p = 1
      by_cases hC : p ∈ Fcl
      · simp only [gFun, hC, ↓reduceIte, hagree p ⟨hC, hp⟩, div_self']
      · simp only [gFun, hC, ↓reduceIte, div_self']) p₀ hp₀_arc p₁ hp₁_arc
  have hθ0 : θarc p₀.val = 0 := by
    change (Real.pi / 3) * ((1 - 0) * min (-1 + 1) 0 - 2 * 0 - 0 * (-1 + 2) / (Real.sin 1 + 2)) = 0
    simp
  have hθ1 : θarc p₁.val = -Real.pi := by
    change (Real.pi / 3) * ((1 - 1) * min (Real.sin 1 + 1) 0 - 2 * 1 -
      1 * (Real.sin 1 + 2) / (Real.sin 1 + 2)) = -Real.pi
    rw [sub_self, zero_mul, zero_sub, one_mul, div_self hsin_pos.ne']
    ring
  change G p₀ - Real.pi * 0 = G p₁ - Real.pi * 1 at heq_cl
  rw [hθ0, hθ1] at heq_arc
  linarith [Real.pi_pos]

/-- If a compact Hausdorff space is the union of two closed subspaces meeting at a single point,
and both have the fixed-point property, then the whole space has the fixed-point property. -/
private theorem fixedPointProperty_of_union_isClosed_inter_singleton
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A B : Set X} (hAc : IsClosed A) (hBc : IsClosed B)
    (hcov : A ∪ B = univ) {p : X} (hpA : p ∈ A) (hpB : p ∈ B) (hinter : A ∩ B = {p})
    (hAF : FixedPointProperty A) (hBF : FixedPointProperty B) :
    FixedPointProperty X := by
  have _ : CompactSpace A := isCompact_iff_compactSpace.mp hAc.isCompact
  have _ : CompactSpace B := isCompact_iff_compactSpace.mp hBc.isCompact
  let a₀ : A := ⟨p, hpA⟩
  let b₀ : B := ⟨p, hpB⟩
  have hW_cmp : CompactSpace (WedgeAt A B a₀ b₀) := by
    refine ⟨?_⟩
    let s : A ⊕ B → WedgeAt A B a₀ b₀ := Sum.elim WedgeAt.inl WedgeAt.inr
    have hs_cont : Continuous s :=
      continuous_sum_dom.2 ⟨WedgeAt.continuous_inl, WedgeAt.continuous_inr⟩
    have hs_surj : Function.Surjective s := by
      intro w
      cases w with
      | glue => exact ⟨Sum.inl a₀, WedgeAt.inl_base⟩
      | left a => exact ⟨Sum.inl a.val, WedgeAt.inl_of_ne a.property⟩
      | right b => exact ⟨Sum.inr b.val, WedgeAt.inr_of_ne b.property⟩
    rw [← hs_surj.range_eq]
    exact isCompact_range hs_cont
  let φ : WedgeAt A B a₀ b₀ → X := WedgeAt.paste Subtype.val Subtype.val
  have hφ_cont : Continuous φ :=
    WedgeAt.continuous_paste continuous_subtype_val continuous_subtype_val rfl
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ hEq
    have hmem : ∀ a : A, ∀ b : B, a.val = b.val → a = a₀ ∧ b = b₀ := by
      intro a b hab
      have hpin : a.val ∈ A ∩ B := ⟨a.property, hab ▸ b.property⟩
      rw [hinter, mem_singleton_iff] at hpin
      exact ⟨Subtype.ext hpin, Subtype.ext (hab.symm.trans hpin)⟩
    cases w₁ with
    | glue =>
      cases w₂ with
      | glue => rfl
      | left a => exact (a.property (Subtype.ext (show a.val = p from hEq.symm))).elim
      | right b => exact (b.property (Subtype.ext (show b.val = p from hEq.symm))).elim
    | left a₁ =>
      cases w₂ with
      | glue => exact (a₁.property (Subtype.ext (show a₁.val.val = p from hEq))).elim
      | left a₂ => exact congrArg WedgeAt.left (Subtype.ext (Subtype.ext hEq))
      | right b₂ => exact (a₁.property (hmem a₁.val b₂.val hEq).1).elim
    | right b₁ =>
      cases w₂ with
      | glue => exact (b₁.property (Subtype.ext (show b₁.val.val = p from hEq))).elim
      | left a₂ => exact (b₁.property (hmem a₂.val b₁.val hEq.symm).2).elim
      | right b₂ => exact congrArg WedgeAt.right (Subtype.ext (Subtype.ext hEq))
  have hφ_surj : Function.Surjective φ := by
    intro x
    rcases (show x ∈ A ∪ B by rw [hcov]; trivial) with hxA | hxB
    · exact ⟨WedgeAt.inl ⟨x, hxA⟩,
        WedgeAt.paste_inl (x₀ := a₀) (y₀ := b₀) Subtype.val Subtype.val ⟨x, hxA⟩⟩
    · exact ⟨WedgeAt.inr ⟨x, hxB⟩,
        WedgeAt.paste_inr (x₀ := a₀) (y₀ := b₀) Subtype.val Subtype.val rfl ⟨x, hxB⟩⟩
  let e : WedgeAt A B a₀ b₀ ≃ₜ X :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩) hφ_cont
  exact (Homeomorph.fixedPointProperty_iff e).1 (wedgeAt_fixedPointProperty_iff.2 ⟨hAF, hBF⟩)

/-- Every point of the Warsaw circle inside the upper-left box `{x < 1/2, y > -3/2}` satisfies
`0 ≤ x` and, if `x > 0`, `y = sin x⁻¹`. -/
private theorem warsawCircle_box_mem_graph {p : WarsawCircle} (hx : 0 < p.val.1)
    (hx1 : p.val.1 < 1) (hy : -3 / 2 < p.val.2) : p.val ∈ SineCurves.graph := by
  rcases p.property with (hgr | ⟨h0, _⟩) | ((⟨h0, _⟩ | ⟨_, hm2⟩) | ⟨h1, _⟩)
  · exact hgr
  · have : p.val.1 = 0 := h0; linarith
  · have : p.val.1 = 0 := h0; linarith
  · have : p.val.2 = -2 := hm2; linarith
  · have : p.val.1 = 1 := h1; linarith

/-- No continuous map from `[0, 1]` into the Warsaw circle approaches the limit segment along the
graph of `sin x⁻¹`: its image is disjoint from `{(x, sin x⁻¹) | 0 < x < δ}` for some `δ > 0`. -/
private theorem warsawCircle_path_misses_tail (γ : C(unitInterval, WarsawCircle)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ t : unitInterval, ¬(0 < (γ t).val.1 ∧ (γ t).val.1 < δ ∧ -3 / 2 < (γ t).val.2) := by
  by_contra h
  push Not at h
  have hseq : ∀ n : ℕ, ∃ t : unitInterval,
      0 < (γ t).val.1 ∧ (γ t).val.1 < 1 / ((n : ℝ) + 3) ∧ -3 / 2 < (γ t).val.2 := fun n ↦
    h (1 / ((n : ℝ) + 3)) (by positivity) (by
      have : (2 : ℝ) < (n : ℝ) + 3 := by linarith
      exact one_div_lt_one_div_of_lt (by norm_num) this)
  let t : ℕ → unitInterval := fun n ↦ (hseq n).choose
  have ht : ∀ n, 0 < (γ (t n)).val.1 ∧ (γ (t n)).val.1 < 1 / ((n : ℝ) + 3) ∧
      -3 / 2 < (γ (t n)).val.2 := fun n ↦ (hseq n).choose_spec
  obtain ⟨t₀, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := t) (fun _ ↦ trivial)
  have hγ_lim : Tendsto (fun k ↦ (γ (t (φ k))).val) atTop (𝓝 (γ t₀).val) :=
    (continuous_subtype_val.comp γ.continuous).continuousAt.tendsto.comp hφ_lim
  have hfst_lim : Tendsto (fun k ↦ (γ (t (φ k))).val.1) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (ht (φ k)).1.le) (fun k ↦ (ht (φ k)).2.1.le) ?_
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h0.comp hφ_mono.tendsto_atTop
  have hfst0 : (γ t₀).val.1 = 0 :=
    tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hγ_lim) hfst_lim
  have hsnd_ge : -1 ≤ (γ t₀).val.2 := by
    refine isClosed_Ici.mem_of_tendsto (continuous_snd.continuousAt.tendsto.comp hγ_lim)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have h1 : (γ (t (φ k))).val.1 < 1 :=
      (ht (φ k)).2.1.trans (by
        have : (1 : ℝ) < (φ k : ℝ) + 3 := by linarith
        exact (div_lt_one (by positivity)).2 this)
    obtain ⟨_, hy⟩ := SineCurves.of_mem_graph
      (warsawCircle_box_mem_graph (ht (φ k)).1 h1 (ht (φ k)).2.2)
    change -1 ≤ (γ (t (φ k))).val.2
    rw [hy]
    exact Real.neg_one_le_sin _
  let Ubox : Set (ℝ × ℝ) := {p | p.1 < 1 / 2 ∧ -3 / 2 < p.2}
  have hUbox_open : IsOpen Ubox :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd)
  have ht₀_mem : (γ t₀).val ∈ Ubox := ⟨by linarith, by linarith⟩
  have hpre_nhds : (fun s : unitInterval ↦ (γ s).val) ⁻¹' Ubox ∈ 𝓝 t₀ :=
    (hUbox_open.preimage (continuous_subtype_val.comp γ.continuous)).mem_nhds ht₀_mem
  obtain ⟨r, hrpos, hrball⟩ := Metric.mem_nhds_iff.1 hpre_nhds
  obtain ⟨k, hkN⟩ := Metric.tendsto_atTop.1 hφ_lim r hrpos
  have hk : t (φ k) ∈ Metric.ball t₀ r := hkN k le_rfl
  let J : Set unitInterval := Metric.ball t₀ r
  have hJ_conn : IsPathConnected J := by
    have hball_eq : Subtype.val '' J = Icc (0 : ℝ) 1 ∩ Ioo ((t₀ : ℝ) - r) ((t₀ : ℝ) + r) := by
      ext x
      simp only [J, mem_image, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt,
        mem_inter_iff, mem_Icc, mem_Ioo]
      constructor
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
        exact ⟨s.property, by linarith, by linarith⟩
      · rintro ⟨hx, h1, h2⟩
        exact ⟨⟨x, hx⟩, ⟨by linarith, by linarith⟩, rfl⟩
    have hconv : Convex ℝ (Subtype.val '' J) :=
      hball_eq ▸ (convex_Icc (0 : ℝ) 1).inter (convex_Ioo _ _)
    have hpc : IsPathConnected (Subtype.val '' J) :=
      hconv.isPathConnected ⟨t₀.val, ⟨t₀, Metric.mem_ball_self hrpos, rfl⟩⟩
    obtain ⟨-, hjoin⟩ := isPathConnected_iff.1 hpc
    refine isPathConnected_iff.2 ⟨⟨t₀, Metric.mem_ball_self hrpos⟩, fun a ha b hb ↦ ?_⟩
    obtain ⟨p, hp⟩ := hjoin a.val ⟨a, ha, rfl⟩ b.val ⟨b, hb, rfl⟩
    have hp_I : ∀ s, p s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
      rcases hp s with ⟨q, _, hq⟩; exact hq ▸ q.property
    refine ⟨{ toFun := fun s ↦ ⟨p s, hp_I s⟩
              continuous_toFun := p.continuous.subtype_mk hp_I
              source' := Subtype.ext p.source
              target' := Subtype.ext p.target }, fun s ↦ ?_⟩
    rcases hp s with ⟨q, hqJ, hqEq⟩
    have hqEq' : q = ⟨p s, hp_I s⟩ := Subtype.ext hqEq
    change ⟨p s, hp_I s⟩ ∈ J
    rw [← hqEq']
    exact hqJ
  have hjoined : JoinedIn (SineCurves.warsawCircle ∩ Ubox) (γ t₀).val (γ (t (φ k))).val := by
    obtain ⟨p, hp⟩ := hJ_conn.joinedIn t₀ (Metric.mem_ball_self hrpos) (t (φ k)) hk
    refine ⟨p.map (continuous_subtype_val.comp γ.continuous), fun s ↦ ⟨(γ (p s)).property, ?_⟩⟩
    exact hrball (hp s)
  have hX0 : ∀ p ∈ SineCurves.warsawCircle ∩ Ubox, 0 ≤ p.1 := by
    rintro p ⟨hpW, _⟩
    rcases hpW with (hgr | ⟨h0, _⟩) | ((⟨h0, _⟩ | ⟨hx, _⟩) | ⟨h1, _⟩)
    · exact (SineCurves.of_mem_graph hgr).1.1.le
    · rw [mem_singleton_iff.1 h0]
    · rw [mem_singleton_iff.1 h0]
    · exact hx.1
    · rw [mem_singleton_iff.1 h1]; exact zero_le_one
  have hXgr : ∀ p ∈ SineCurves.warsawCircle ∩ Ubox, 0 < p.1 → p.2 = Real.sin p.1⁻¹ := by
    rintro p ⟨hpW, hx, hy⟩ hpos
    exact (SineCurves.of_mem_graph
      (warsawCircle_box_mem_graph (p := ⟨p, hpW⟩) hpos (by linarith) hy)).2
  have hzero := SineCurves.fst_eq_zero_of_joinedIn hX0 hXgr hjoined hfst0
  exact (ht (φ k)).1.ne' hzero

/-- Explicit piecewise-linear parametrization of the lower closing arc
`A = {0} × [-2, -1] ∪ [0, 1] × {-2} ∪ {1} × [-2, sin 1]` from `(0, -1)` to `(1, sin 1)`. -/
private def warsawLowerArcParam : C(unitInterval, ℝ × ℝ) :=
  let f : ℝ → ℝ × ℝ := fun t ↦
    if t ≤ 1 / 3 then (0, -1 - 3 * t)
    else if t ≤ 2 / 3 then (3 * t - 1, -2)
    else (1, -2 + (3 * t - 2) * (Real.sin 1 + 2))
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun t : ℝ ↦ ((0 : ℝ), -1 - 3 * t)) := by fun_prop
    have h2 : Continuous (fun t : ℝ ↦ (3 * t - 1, (-2 : ℝ))) := by fun_prop
    have h3 : Continuous (fun t : ℝ ↦ ((1 : ℝ), -2 + (3 * t - 2) * (Real.sin 1 + 2))) := by
      fun_prop
    have h23 : Continuous (fun t : ℝ ↦ if t ≤ 2 / 3 then (3 * t - 1, (-2 : ℝ))
        else (1, -2 + (3 * t - 2) * (Real.sin 1 + 2))) := by
      refine Continuous.if ?_ h2 h3
      intro t ht
      have htEq : t = 2 / 3 := frontier_le_subset_eq continuous_id continuous_const ht
      subst htEq
      apply Prod.ext <;> ring
    refine Continuous.if ?_ h1 h23
    intro t ht
    have htEq : t = 1 / 3 := frontier_le_subset_eq continuous_id continuous_const ht
    subst htEq
    have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
    simp only [hle, ↓reduceIte]
    apply Prod.ext <;> ring
  ⟨fun t ↦ f (t : ℝ), hf_cont.comp continuous_subtype_val⟩

/-- `warsawLowerArcParam` is injective on `[0, 1]`. -/
private theorem warsawLowerArcParam_injective : Function.Injective warsawLowerArcParam := by
  have hsin_pos : 0 < Real.sin 1 + 2 := by linarith [Real.neg_one_le_sin 1]
  intro s t hEq
  apply Subtype.ext
  have hs0 : (0 : ℝ) ≤ s := s.property.1
  have hs1 : (s : ℝ) ≤ 1 := s.property.2
  have ht0 : (0 : ℝ) ≤ t := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  change (if (s : ℝ) ≤ 1 / 3 then _ else if (s : ℝ) ≤ 2 / 3 then _ else _) =
    (if (t : ℝ) ≤ 1 / 3 then _ else if (t : ℝ) ≤ 2 / 3 then _ else _) at hEq
  split_ifs at hEq with h1 h2 h3 h4 h5 h6
  · have h2' := congrArg Prod.snd hEq; linarith
  · have h1' := congrArg Prod.fst hEq; have h2' := congrArg Prod.snd hEq; linarith
  · have h1' := congrArg Prod.fst hEq; linarith
  · have h1' := congrArg Prod.fst hEq; have h2' := congrArg Prod.snd hEq; linarith
  · have h1' := congrArg Prod.fst hEq; linarith
  · have h1' := congrArg Prod.fst hEq; have h2' := congrArg Prod.snd hEq; nlinarith
  · have h1' := congrArg Prod.fst hEq; linarith
  · have h1' := congrArg Prod.fst hEq; have h2' := congrArg Prod.snd hEq; nlinarith
  · have h2' := congrArg Prod.snd hEq; nlinarith

/-- The range of `warsawLowerArcParam` is `{0} × [-2, -1] ∪ [0, 1] × {-2} ∪ {1} × [-2, sin 1]`. -/
private theorem range_warsawLowerArcParam :
    range warsawLowerArcParam =
      ({0} ×ˢ Icc (-2 : ℝ) (-1) ∪ Icc (0 : ℝ) 1 ×ˢ {-2} ∪ {1} ×ˢ Icc (-2 : ℝ) (Real.sin 1)) := by
  have hsin_pos : 0 < Real.sin 1 + 2 := by linarith [Real.neg_one_le_sin 1]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    have ht0 : (0 : ℝ) ≤ t := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    change (if (t : ℝ) ≤ 1 / 3 then _ else if (t : ℝ) ≤ 2 / 3 then _ else _) ∈ _
    split_ifs with h1 h2
    · exact Or.inl (Or.inl ⟨rfl, by linarith, by linarith⟩)
    · exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, rfl⟩)
    · exact Or.inr ⟨rfl, by nlinarith, by nlinarith⟩
  · rintro ((⟨h0, hy1, hy2⟩ | ⟨⟨hx1, hx2⟩, hm2⟩) | ⟨h1, hy1, hy2⟩)
    · refine ⟨⟨(-1 - p.2) / 3, by linarith, by linarith⟩, ?_⟩
      change (if (-1 - p.2) / 3 ≤ 1 / 3 then _ else _) = p
      have hle : (-1 - p.2) / 3 ≤ 1 / 3 := by linarith
      simp only [hle, ↓reduceIte]
      have hp1 : p.1 = 0 := h0
      exact Prod.ext hp1.symm (by ring)
    · refine ⟨⟨(p.1 + 1) / 3, by linarith, by linarith⟩, ?_⟩
      change (if (p.1 + 1) / 3 ≤ 1 / 3 then _ else if (p.1 + 1) / 3 ≤ 2 / 3 then _ else _) = p
      have hle2 : (p.1 + 1) / 3 ≤ 2 / 3 := by linarith
      by_cases hle1 : (p.1 + 1) / 3 ≤ 1 / 3
      · simp only [hle1, ↓reduceIte]
        have hp1 : p.1 = 0 := by linarith
        have hp2 : p.2 = -2 := hm2
        exact Prod.ext hp1.symm (by linarith)
      · simp only [hle1, hle2, ↓reduceIte]
        have hp2 : p.2 = -2 := hm2
        exact Prod.ext (by ring) hp2.symm
    · refine ⟨⟨(2 + (p.2 + 2) / (Real.sin 1 + 2)) / 3,
        by have : 0 ≤ (p.2 + 2) / (Real.sin 1 + 2) := div_nonneg (by linarith) hsin_pos.le
           linarith,
        by have : (p.2 + 2) / (Real.sin 1 + 2) ≤ 1 := (div_le_one hsin_pos).2 (by linarith)
           linarith⟩, ?_⟩
      change (if (2 + (p.2 + 2) / (Real.sin 1 + 2)) / 3 ≤ 1 / 3 then _
        else if (2 + (p.2 + 2) / (Real.sin 1 + 2)) / 3 ≤ 2 / 3 then _ else _) = p
      have hdiv0 : 0 ≤ (p.2 + 2) / (Real.sin 1 + 2) := div_nonneg (by linarith) hsin_pos.le
      have hnot1 : ¬(2 + (p.2 + 2) / (Real.sin 1 + 2)) / 3 ≤ 1 / 3 := by linarith
      by_cases hle2 : (2 + (p.2 + 2) / (Real.sin 1 + 2)) / 3 ≤ 2 / 3
      · simp only [hnot1, hle2, ↓reduceIte]
        have hdiv0' : (p.2 + 2) / (Real.sin 1 + 2) = 0 := by linarith
        have hp2 : p.2 = -2 := by
          have := (div_eq_zero_iff.1 hdiv0').resolve_right hsin_pos.ne'
          linarith
        have hp1 : p.1 = 1 := h1
        exact Prod.ext (by linarith) hp2.symm
      · simp only [hnot1, hle2, ↓reduceIte]
        have hp1 : p.1 = 1 := h1
        refine Prod.ext hp1.symm ?_
        have hmul : (3 * ((2 + (p.2 + 2) / (Real.sin 1 + 2)) / 3) - 2) * (Real.sin 1 + 2) =
            p.2 + 2 := by
          have : 3 * ((2 + (p.2 + 2) / (Real.sin 1 + 2)) / 3) - 2 =
              (p.2 + 2) / (Real.sin 1 + 2) := by ring
          rw [this, div_mul_cancel₀ _ hsin_pos.ne']
        linarith

/-- For any `δ ∈ (0, 1]`, the complement `WarsawCircle \ {(x, sin x⁻¹) | 0 < x < δ}` is a
continuous image of `[0, 1]`. -/
private theorem warsawCircle_compl_tail_image_I {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ α : C(unitInterval, WarsawCircle),
      ∀ p : WarsawCircle, ¬(0 < p.val.1 ∧ p.val.1 < δ ∧ -3 / 2 < p.val.2) → p ∈ range α := by
  have hmem_low : ∀ t : unitInterval, warsawLowerArcParam t ∈ SineCurves.warsawCircle := fun t ↦ by
    have hmem := range_warsawLowerArcParam ▸ mem_range_self t
    rcases hmem with (⟨h0, hy1, hy2⟩ | hbot) | hright
    · exact Or.inr (Or.inl (Or.inl ⟨h0, hy1, by linarith⟩))
    · exact Or.inr (Or.inl (Or.inr hbot))
    · exact Or.inr (Or.inr hright)
  let seg1 : ℝ → ℝ × ℝ := fun t ↦ (0, 1 - 6 * t)
  let seg2 : ℝ → ℝ × ℝ := fun t ↦
    warsawLowerArcParam ⟨max 0 (min 1 (3 * t - 1)), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩
  let x3 : ℝ → ℝ := fun t ↦ max δ (1 - (3 * t - 2) * (1 - δ))
  let seg3 : ℝ → ℝ × ℝ := fun t ↦ (x3 t, Real.sin (x3 t)⁻¹)
  let raw : ℝ → ℝ × ℝ := fun t ↦
    if t ≤ 1 / 3 then seg1 t else if t ≤ 2 / 3 then seg2 t else seg3 t
  have hlow0 : warsawLowerArcParam 0 = (0, -1) := by
    change (if (0 : ℝ) ≤ 1 / 3 then ((0 : ℝ), -1 - 3 * 0) else _) = _
    norm_num
  have hlow1 : warsawLowerArcParam 1 = (1, Real.sin 1) := by
    change (if (1 : ℝ) ≤ 1 / 3 then _ else if (1 : ℝ) ≤ 2 / 3 then _ else _) = _
    norm_num
  have hraw_mem : ∀ t : unitInterval, raw (t : ℝ) ∈ SineCurves.warsawCircle := by
    intro t
    have ht0 : (0 : ℝ) ≤ t := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    dsimp only [raw]
    split_ifs with h1 h2
    · exact Or.inl (Or.inr ⟨rfl, by linarith, by linarith⟩)
    · exact hmem_low _
    · refine Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨lt_of_lt_of_le hδ0 (le_max_left _ _), ?_⟩))
      exact max_le hδ1 (by nlinarith)
  have hraw_cont : Continuous raw := by
    have h1 : Continuous seg1 := by dsimp only [seg1]; fun_prop
    have h2 : Continuous seg2 :=
      warsawLowerArcParam.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    have hx3_cont : Continuous x3 := by dsimp only [x3]; fun_prop
    have hx3_ne : ∀ t : ℝ, x3 t ≠ 0 := fun t ↦ (lt_of_lt_of_le hδ0 (le_max_left _ _)).ne'
    have h3 : Continuous seg3 :=
      hx3_cont.prodMk (Real.continuous_sin.comp (hx3_cont.inv₀ hx3_ne))
    have h23 : Continuous (fun t ↦ if t ≤ 2 / 3 then seg2 t else seg3 t) := by
      refine Continuous.if ?_ h2 h3
      intro t ht
      have htEq : t = 2 / 3 := frontier_le_subset_eq continuous_id continuous_const ht
      subst htEq
      have harg : (⟨max 0 (min 1 (3 * (2 / 3 : ℝ) - 1)), le_max_left _ _,
          max_le zero_le_one (min_le_left _ _)⟩ : unitInterval) = 1 :=
        Subtype.ext (by change max (0 : ℝ) (min 1 (3 * (2 / 3 : ℝ) - 1)) = 1; norm_num)
      have hx3_at : x3 (2 / 3) = 1 := by
        dsimp only [x3]
        have : 1 - (3 * (2 / 3 : ℝ) - 2) * (1 - δ) = 1 := by ring
        rw [this, max_eq_right hδ1]
      dsimp only [seg2, seg3]
      rw [harg, hlow1, hx3_at]
      simp
    refine Continuous.if ?_ h1 h23
    intro t ht
    have htEq : t = 1 / 3 := frontier_le_subset_eq continuous_id continuous_const ht
    subst htEq
    have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
    have harg : (⟨max 0 (min 1 (3 * (1 / 3 : ℝ) - 1)), le_max_left _ _,
        max_le zero_le_one (min_le_left _ _)⟩ : unitInterval) = 0 :=
      Subtype.ext (by change max (0 : ℝ) (min 1 (3 * (1 / 3 : ℝ) - 1)) = 0; norm_num)
    simp only [hle, ↓reduceIte, seg1, seg2, harg, hlow0]
    apply Prod.ext <;> norm_num
  let α : C(unitInterval, WarsawCircle) :=
    ⟨fun t ↦ ⟨raw (t : ℝ), hraw_mem t⟩, (hraw_cont.comp continuous_subtype_val).subtype_mk hraw_mem⟩
  refine ⟨α, fun p hp ↦ ?_⟩
  rcases p.property with (hgr | ⟨h0, hy1, hy2⟩) | ((⟨h0, hy1, hy2⟩ | hbot) | hright)
  · obtain ⟨⟨hx0, hx1⟩, hy⟩ := SineCurves.of_mem_graph hgr
    have hδle : δ ≤ p.val.1 := by
      by_contra hlt
      exact hp ⟨hx0, lt_of_not_ge hlt, by rw [hy]; linarith [Real.neg_one_le_sin p.val.1⁻¹]⟩
    by_cases hδeq : δ = 1
    · have hp1 : p.val.1 = 1 := le_antisymm hx1 (hδeq ▸ hδle)
      refine ⟨1, Subtype.ext ?_⟩
      change raw 1 = p.val
      dsimp only [raw, seg3, x3]
      have h1 : ¬((1 : ℝ) ≤ 1 / 3) := by norm_num
      have h2 : ¬((1 : ℝ) ≤ 2 / 3) := by norm_num
      simp only [h1, h2, ↓reduceIte, hδeq, sub_self, mul_zero, sub_zero, max_self]
      exact Prod.ext hp1.symm (by rw [hy, hp1])
    · have h1δ : 0 < 1 - δ := by linarith [lt_of_le_of_ne hδ1 hδeq]
      let u : ℝ := (1 - p.val.1) / (1 - δ)
      have hu0 : 0 ≤ u := div_nonneg (by linarith) h1δ.le
      have hu1 : u ≤ 1 := (div_le_one h1δ).2 (by linarith)
      let t : unitInterval := ⟨(2 + u) / 3, by linarith, by linarith⟩
      refine ⟨t, Subtype.ext ?_⟩
      change raw ((2 + u) / 3) = p.val
      dsimp only [raw]
      have hnot1 : ¬((2 + u) / 3 ≤ 1 / 3) := by linarith
      by_cases hle2 : (2 + u) / 3 ≤ 2 / 3
      · have hu0' : u = 0 := by linarith
        have hp1 : p.val.1 = 1 := by
          have := (div_eq_zero_iff.1 hu0').resolve_right h1δ.ne'
          linarith
        simp only [hnot1, hle2, ↓reduceIte, seg2]
        have harg : (⟨max 0 (min 1 (3 * ((2 + u) / 3) - 1)), le_max_left _ _,
            max_le zero_le_one (min_le_left _ _)⟩ : unitInterval) = 1 :=
          Subtype.ext (by
            change max (0 : ℝ) (min 1 (3 * ((2 + u) / 3) - 1)) = 1; rw [hu0']; norm_num)
        rw [harg, hlow1]
        exact Prod.ext hp1.symm (by simpa [hp1] using hy.symm)
      · simp only [hnot1, hle2, ↓reduceIte, seg3, x3]
        have hmul : 1 - (3 * ((2 + u) / 3) - 2) * (1 - δ) = p.val.1 := by
          have : 3 * ((2 + u) / 3) - 2 = u := by ring
          rw [this, show u * (1 - δ) = 1 - p.val.1 from div_mul_cancel₀ _ h1δ.ne']
          ring
        rw [hmul, max_eq_right hδle]
        exact Prod.ext rfl hy.symm
  · let t : unitInterval := ⟨(1 - p.val.2) / 6, by linarith, by linarith⟩
    refine ⟨t, Subtype.ext ?_⟩
    change raw ((1 - p.val.2) / 6) = p.val
    have hle : (1 - p.val.2) / 6 ≤ 1 / 3 := by linarith
    dsimp only [raw]
    simp only [hle, ↓reduceIte, seg1]
    have hp1 : p.val.1 = 0 := h0
    exact Prod.ext hp1.symm (by ring)
  · by_cases hy : -1 ≤ p.val.2
    · let t : unitInterval := ⟨(1 - p.val.2) / 6, by linarith, by linarith⟩
      refine ⟨t, Subtype.ext ?_⟩
      change raw ((1 - p.val.2) / 6) = p.val
      have hle : (1 - p.val.2) / 6 ≤ 1 / 3 := by linarith
      dsimp only [raw]
      simp only [hle, ↓reduceIte, seg1]
      have hp1 : p.val.1 = 0 := h0
      exact Prod.ext hp1.symm (by ring)
    · have hmem : p.val ∈ range warsawLowerArcParam := by
        rw [range_warsawLowerArcParam]; exact Or.inl (Or.inl ⟨h0, hy1, le_of_not_ge hy⟩)
      obtain ⟨s, hs⟩ := hmem
      have hs0le : (0 : ℝ) ≤ s := s.property.1
      have hs1le : (s : ℝ) ≤ 1 := s.property.2
      let t : unitInterval := ⟨(1 + (s : ℝ)) / 3, by linarith, by linarith⟩
      refine ⟨t, Subtype.ext ?_⟩
      change raw ((1 + (s : ℝ)) / 3) = p.val
      dsimp only [raw]
      have hle2 : (1 + (s : ℝ)) / 3 ≤ 2 / 3 := by linarith
      by_cases hle1 : (1 + (s : ℝ)) / 3 ≤ 1 / 3
      · have hs0 : s = 0 := Subtype.ext (by change (s : ℝ) = 0; linarith)
        rw [hs0, hlow0] at hs
        simp only [hle1, ↓reduceIte, seg1]
        rw [← hs]; apply Prod.ext <;> linarith
      · simp only [hle1, hle2, ↓reduceIte, seg2]
        have harg : (⟨max 0 (min 1 (3 * ((1 + (s : ℝ)) / 3) - 1)), le_max_left _ _,
            max_le zero_le_one (min_le_left _ _)⟩ : unitInterval) = s := by
          apply Subtype.ext
          change max 0 (min 1 (3 * ((1 + (s : ℝ)) / 3) - 1)) = (s : ℝ)
          have : 3 * ((1 + (s : ℝ)) / 3) - 1 = (s : ℝ) := by ring
          rw [this, min_eq_right hs1le, max_eq_right hs0le]
        rw [harg, hs]
  · have hmem : p.val ∈ range warsawLowerArcParam := by
      rw [range_warsawLowerArcParam]; exact Or.inl (Or.inr hbot)
    obtain ⟨s, hs⟩ := hmem
    have hs0le : (0 : ℝ) ≤ s := s.property.1
    have hs1le : (s : ℝ) ≤ 1 := s.property.2
    let t : unitInterval := ⟨(1 + (s : ℝ)) / 3, by linarith, by linarith⟩
    refine ⟨t, Subtype.ext ?_⟩
    change raw ((1 + (s : ℝ)) / 3) = p.val
    dsimp only [raw]
    have hle2 : (1 + (s : ℝ)) / 3 ≤ 2 / 3 := by linarith
    by_cases hle1 : (1 + (s : ℝ)) / 3 ≤ 1 / 3
    · have hs0 : s = 0 := Subtype.ext (by change (s : ℝ) = 0; linarith)
      rw [hs0, hlow0] at hs
      have hp2 : p.val.2 = -2 := hbot.2
      rw [← hs] at hp2; norm_num at hp2
    · simp only [hle1, hle2, ↓reduceIte, seg2]
      have harg : (⟨max 0 (min 1 (3 * ((1 + (s : ℝ)) / 3) - 1)), le_max_left _ _,
          max_le zero_le_one (min_le_left _ _)⟩ : unitInterval) = s := by
        apply Subtype.ext
        change max 0 (min 1 (3 * ((1 + (s : ℝ)) / 3) - 1)) = (s : ℝ)
        have : 3 * ((1 + (s : ℝ)) / 3) - 1 = (s : ℝ) := by ring
        rw [this, min_eq_right hs1le, max_eq_right hs0le]
      rw [harg, hs]
  · have hmem : p.val ∈ range warsawLowerArcParam := by
      rw [range_warsawLowerArcParam]; exact Or.inr hright
    obtain ⟨s, hs⟩ := hmem
    have hs0le : (0 : ℝ) ≤ s := s.property.1
    have hs1le : (s : ℝ) ≤ 1 := s.property.2
    let t : unitInterval := ⟨(1 + (s : ℝ)) / 3, by linarith, by linarith⟩
    refine ⟨t, Subtype.ext ?_⟩
    change raw ((1 + (s : ℝ)) / 3) = p.val
    dsimp only [raw]
    have hle2 : (1 + (s : ℝ)) / 3 ≤ 2 / 3 := by linarith
    by_cases hle1 : (1 + (s : ℝ)) / 3 ≤ 1 / 3
    · have hs0 : s = 0 := Subtype.ext (by change (s : ℝ) = 0; linarith)
      rw [hs0, hlow0] at hs
      have hp1 : p.val.1 = 1 := hright.1
      rw [← hs] at hp1; norm_num at hp1
    · simp only [hle1, hle2, ↓reduceIte, seg2]
      have harg : (⟨max 0 (min 1 (3 * ((1 + (s : ℝ)) / 3) - 1)), le_max_left _ _,
          max_le zero_le_one (min_le_left _ _)⟩ : unitInterval) = s := by
        apply Subtype.ext
        change max 0 (min 1 (3 * ((1 + (s : ℝ)) / 3) - 1)) = (s : ℝ)
        have : 3 * ((1 + (s : ℝ)) / 3) - 1 = (s : ℝ) := by ring
        rw [this, min_eq_right hs1le, max_eq_right hs0le]
      rw [harg, hs]

/-- For any natural `k`, the period-scaled closed topologist's sine curve up to
`a = (1 + 2 k π)⁻¹` inside the Warsaw circle has the fixed-point property. -/
private theorem warsawCircle_period_scaled_fpp (k : ℕ) :
    FixedPointProperty {p : WarsawCircle |
      p.val ∈ SineCurves.limitSegment ∨
        (p.val ∈ SineCurves.graph ∧ p.val.1 ≤ (1 + 2 * (k : ℝ) * Real.pi)⁻¹)} := by
  have hfst_nonneg : ∀ p : ClosedTopologistsSineCurve, 0 ≤ p.val.1 := fun p ↦ by
    rcases p.property with hgr | ⟨h0, _⟩
    · exact (SineCurves.of_mem_graph hgr).1.1.le
    · rw [mem_singleton_iff.1 h0]
  let c : ℝ := 2 * (k : ℝ) * Real.pi
  have hc0 : 0 ≤ c := by positivity
  let a : ℝ := (1 + c)⁻¹
  let Sa : Set WarsawCircle :=
    {p | p.val ∈ SineCurves.limitSegment ∨ (p.val ∈ SineCurves.graph ∧ p.val.1 ≤ a)}
  let φ : ClosedTopologistsSineCurve → Sa := fun p ↦
    ⟨⟨(p.val.1 / (1 + c * p.val.1), p.val.2), by
      rcases p.property with hgr | ⟨h0, hy⟩
      · obtain ⟨⟨hx0, hx1⟩, hy⟩ := SineCurves.of_mem_graph hgr
        have hden : 0 < 1 + c * p.val.1 := by nlinarith
        have hu0 : 0 < p.val.1 / (1 + c * p.val.1) := div_pos hx0 hden
        have hu1 : p.val.1 / (1 + c * p.val.1) ≤ 1 := (div_le_one hden).2 (by nlinarith)
        have hinv : (p.val.1 / (1 + c * p.val.1))⁻¹ = p.val.1⁻¹ + c := by
          field_simp [hx0.ne', hden.ne']
        have hsin : Real.sin (p.val.1 / (1 + c * p.val.1))⁻¹ = p.val.2 := by
          rw [hinv, hy]
          dsimp only [c]
          have heq : p.val.1⁻¹ + 2 * (k : ℝ) * Real.pi = p.val.1⁻¹ + (k : ℕ) * (2 * Real.pi) :=
            by ring
          rw [heq, Real.sin_add_nat_mul_two_pi]
        rw [← hsin]
        exact Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨hu0, hu1⟩))
      · have hp1 : p.val.1 = 0 := h0
        rw [hp1, zero_div]
        exact Or.inl (Or.inr ⟨rfl, hy⟩)⟩, by
      rcases p.property with hgr | ⟨h0, hy⟩
      · right
        obtain ⟨⟨hx0, hx1⟩, hy⟩ := SineCurves.of_mem_graph hgr
        have hden : 0 < 1 + c * p.val.1 := by nlinarith
        have hu0 : 0 < p.val.1 / (1 + c * p.val.1) := div_pos hx0 hden
        have hu1 : p.val.1 / (1 + c * p.val.1) ≤ 1 := (div_le_one hden).2 (by nlinarith)
        have hinv : (p.val.1 / (1 + c * p.val.1))⁻¹ = p.val.1⁻¹ + c := by
          field_simp [hx0.ne', hden.ne']
        have hsin : Real.sin (p.val.1 / (1 + c * p.val.1))⁻¹ = p.val.2 := by
          rw [hinv, hy]
          dsimp only [c]
          have heq : p.val.1⁻¹ + 2 * (k : ℝ) * Real.pi = p.val.1⁻¹ + (k : ℕ) * (2 * Real.pi) :=
            by ring
          rw [heq, Real.sin_add_nat_mul_two_pi]
        refine ⟨?_, ?_⟩
        · change (p.val.1 / (1 + c * p.val.1), p.val.2) ∈ SineCurves.graph
          rw [← hsin]; exact SineCurves.mk_mem_graph ⟨hu0, hu1⟩
        · change p.val.1 / (1 + c * p.val.1) ≤ (1 + c)⁻¹
          rw [div_le_iff₀ hden]
          have : p.val.1 * (1 + c) ≤ 1 + c * p.val.1 := by nlinarith
          calc p.val.1 ≤ (1 + c * p.val.1) / (1 + c) :=
                (le_div_iff₀ (by linarith : 0 < 1 + c)).2 (by linarith)
            _ = (1 + c)⁻¹ * (1 + c * p.val.1) := by ring
      · left
        have hp1 : p.val.1 = 0 := h0
        change (p.val.1 / (1 + c * p.val.1), p.val.2) ∈ SineCurves.limitSegment
        rw [hp1, zero_div]
        exact ⟨rfl, hy⟩⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
    refine (continuous_fst.comp continuous_subtype_val).div
      (continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_subtype_val))) ?_
    intro p
    have hx0 : 0 ≤ p.val.1 := hfst_nonneg p
    nlinarith
  have hφ_inj : Function.Injective φ := by
    intro p q hEq
    have h1 : p.val.1 / (1 + c * p.val.1) = q.val.1 / (1 + c * q.val.1) :=
      congrArg (fun z : Sa ↦ z.val.val.1) hEq
    have h2 : p.val.2 = q.val.2 := congrArg (fun z : Sa ↦ z.val.val.2) hEq
    have hp0 : 0 ≤ p.val.1 := hfst_nonneg p
    have hq0 : 0 ≤ q.val.1 := hfst_nonneg q
    have hdp : 0 < 1 + c * p.val.1 := by nlinarith
    have hdq : 0 < 1 + c * q.val.1 := by nlinarith
    rw [div_eq_div_iff hdp.ne' hdq.ne'] at h1
    exact Subtype.ext (Prod.ext (by nlinarith) h2)
  have hφ_surj : Function.Surjective φ := by
    intro z
    rcases z.property with ⟨h0, hy⟩ | ⟨hgr, hle⟩
    · refine ⟨⟨(0, z.val.val.2), Or.inr ⟨rfl, hy⟩⟩, Subtype.ext (Subtype.ext ?_)⟩
      have hz1 : z.val.val.1 = 0 := h0
      apply Prod.ext
      · change (0 : ℝ) / _ = z.val.val.1; rw [zero_div, hz1]
      · rfl
    · obtain ⟨⟨hu0, _⟩, hy⟩ := SineCurves.of_mem_graph hgr
      have h1cu : 0 < 1 - c * z.val.val.1 := by
        have : c * z.val.val.1 ≤ c * (1 + c)⁻¹ := mul_le_mul_of_nonneg_left hle hc0
        have hlt : c * (1 + c)⁻¹ < 1 := by
          rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
        linarith
      let x : ℝ := z.val.val.1 / (1 - c * z.val.val.1)
      have hx0 : 0 < x := div_pos hu0 h1cu
      have hx1 : x ≤ 1 := by
        rw [div_le_one h1cu]
        have : z.val.val.1 * (1 + c) ≤ 1 := by
          calc z.val.val.1 * (1 + c) ≤ (1 + c)⁻¹ * (1 + c) :=
                mul_le_mul_of_nonneg_right hle (by linarith)
            _ = 1 := inv_mul_cancel₀ (by linarith)
        linarith
      have hback : x / (1 + c * x) = z.val.val.1 := by
        dsimp only [x]
        have hden : 1 + c * (z.val.val.1 / (1 - c * z.val.val.1)) =
            1 / (1 - c * z.val.val.1) := by
          field_simp [h1cu.ne']; ring
        rw [hden, div_div_div_cancel_right₀ h1cu.ne', div_one]
      have hinv : x⁻¹ + c = z.val.val.1⁻¹ := by
        dsimp only [x]
        field_simp [hu0.ne', h1cu.ne']
        ring
      have hsin : Real.sin x⁻¹ = z.val.val.2 := by
        rw [hy, ← hinv]
        dsimp only [c]
        have heq : x⁻¹ + 2 * (k : ℝ) * Real.pi = x⁻¹ + (k : ℕ) * (2 * Real.pi) := by ring
        rw [heq, Real.sin_add_nat_mul_two_pi]
      refine ⟨⟨(x, z.val.val.2), Or.inl (by
        rw [← hsin]; exact SineCurves.mk_mem_graph ⟨hx0, hx1⟩)⟩,
        Subtype.ext (Subtype.ext (Prod.ext hback rfl))⟩
  let e : ClosedTopologistsSineCurve ≃ₜ Sa :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩) hφ_cont
  exact (Homeomorph.fixedPointProperty_iff e).1 closedSineCurve_fixedPointProperty

/-- For any `b ∈ (0, 1]`, the truncated closed topologist's sine curve
`limitSegment ∪ {(x, sin x⁻¹) | 0 < x ≤ b}` has the fixed-point property. -/
private theorem warsawCircle_scaled_closedSineCurve_fpp {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    FixedPointProperty {p : WarsawCircle |
      p.val ∈ SineCurves.limitSegment ∨ (p.val ∈ SineCurves.graph ∧ p.val.1 ≤ b)} := by
  let S (r : ℝ) : Set WarsawCircle :=
    {p | p.val ∈ SineCurves.limitSegment ∨ (p.val ∈ SineCurves.graph ∧ p.val.1 ≤ r)}
  have hS_closed : ∀ r : ℝ, 0 ≤ r → IsClosed (S r) := fun r hr ↦ by
    have hEq : S r = {p : WarsawCircle | p.val ∈ SineCurves.closedSineCurve ∧ p.val.1 ≤ r} := by
      ext p
      simp only [S, mem_ofPred_eq]
      constructor
      · rintro (hl | ⟨hgr, hle⟩)
        · exact ⟨Or.inr hl, by have : p.val.1 = 0 := hl.1; linarith⟩
        · exact ⟨Or.inl hgr, hle⟩
      · rintro ⟨hgr | hl, hle⟩
        · exact Or.inr ⟨hgr, hle⟩
        · exact Or.inl hl
    rw [hEq]
    exact (SineCurves.isClosed_closedSineCurve.preimage continuous_subtype_val).inter
      (isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const)
  obtain ⟨k, hk⟩ := exists_nat_gt (b⁻¹)
  let a : ℝ := (1 + 2 * (k : ℝ) * Real.pi)⁻¹
  have ha0 : 0 < a := inv_pos.2 (by positivity)
  have hab : a < b := by
    have hlt : b⁻¹ < 1 + 2 * (k : ℝ) * Real.pi := by
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    have := inv_strictAnti₀ (inv_pos.2 hb0) hlt
    simpa [a] using this
  have _ : CompactSpace (S b) := isCompact_iff_compactSpace.mp (hS_closed b hb0.le).isCompact
  let A : Set (S b) := {z | z.val ∈ S a}
  let B : Set (S b) := {z | a ≤ z.val.val.1}
  have hAc : IsClosed A := (hS_closed a ha0.le).preimage continuous_subtype_val
  have hBc : IsClosed B :=
    isClosed_le continuous_const
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hcov : A ∪ B = univ := eq_univ_of_forall fun z ↦ by
    by_cases hle : z.val.val.1 ≤ a
    · left
      rcases z.property with hl | ⟨hgr, _⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hgr, hle⟩
    · exact Or.inr (le_of_not_ge hle)
  let pA : WarsawCircle := ⟨(a, Real.sin a⁻¹),
    Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨ha0, hab.le.trans hb1⟩))⟩
  have hpAb : pA ∈ S b := Or.inr ⟨SineCurves.mk_mem_graph ⟨ha0, hab.le.trans hb1⟩, hab.le⟩
  let p : S b := ⟨pA, hpAb⟩
  have hpA : p ∈ A := Or.inr ⟨SineCurves.mk_mem_graph ⟨ha0, hab.le.trans hb1⟩, le_rfl⟩
  have hpB : p ∈ B := by change a ≤ a; exact le_rfl
  have hinter : A ∩ B = {p} := by
    ext z
    simp only [A, B, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hzA, hzB⟩
      rcases hzA with ⟨h0, _⟩ | ⟨hgr, hle⟩
      · have : z.val.val.1 = 0 := h0; linarith
      · have hx : z.val.val.1 = a := le_antisymm hle hzB
        have hy : z.val.val.2 = Real.sin a⁻¹ := by rw [← hx]; exact (SineCurves.of_mem_graph hgr).2
        exact Subtype.ext (Subtype.ext (Prod.ext hx hy))
    · rintro rfl; exact ⟨hpA, hpB⟩
  have hAF : FixedPointProperty A := by
    have hsub : S a ⊆ S b := fun z hz ↦ by
      rcases hz with hl | ⟨hgr, hle⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hgr, hle.trans hab.le⟩
    let eA : S a ≃ₜ A :=
      { toFun := fun z ↦ ⟨⟨z.val, hsub z.property⟩, z.property⟩
        invFun := fun z ↦ ⟨z.val.val, z.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          (continuous_subtype_val.subtype_mk (fun z : S a ↦ hsub z.property)).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact (Homeomorph.fixedPointProperty_iff eA).1 (warsawCircle_period_scaled_fpp k)
  have hBF : FixedPointProperty B := by
    let ψ : unitInterval → B := fun t ↦
      let x := a + (t : ℝ) * (b - a)
      have hx0 : 0 < x := by have := t.property.1; dsimp [x]; nlinarith
      have hxb : x ≤ b := by have := t.property.2; dsimp [x]; nlinarith
      ⟨⟨⟨(x, Real.sin x⁻¹), Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨hx0, hxb.trans hb1⟩))⟩,
        Or.inr ⟨SineCurves.mk_mem_graph ⟨hx0, hxb.trans hb1⟩, hxb⟩⟩,
        by change a ≤ x; have := t.property.1; dsimp [x]; nlinarith⟩
    have hψ_cont : Continuous ψ := by
      have hx_cont : Continuous fun t : unitInterval ↦ a + (t : ℝ) * (b - a) := by fun_prop
      have hx_ne : ∀ t : unitInterval, a + (t : ℝ) * (b - a) ≠ 0 := fun t ↦ by
        have ht0 : (0 : ℝ) ≤ t := t.property.1
        have : 0 < a + (t : ℝ) * (b - a) := by nlinarith
        exact this.ne'
      exact ((hx_cont.prodMk (Real.continuous_sin.comp (hx_cont.inv₀ hx_ne))).subtype_mk _
        |>.subtype_mk _).subtype_mk _
    have hψ_inj : Function.Injective ψ := by
      intro s t hEq
      have h1 := congrArg (fun z : B ↦ z.val.val.val.1) hEq
      change a + (s : ℝ) * (b - a) = a + (t : ℝ) * (b - a) at h1
      exact Subtype.ext (by nlinarith)
    have hψ_surj : Function.Surjective ψ := by
      intro z
      have hza : a ≤ z.val.val.val.1 := z.property
      rcases z.val.property with ⟨h0, _⟩ | ⟨hgr, hle⟩
      · have : z.val.val.val.1 = 0 := h0; linarith
      · have hy := (SineCurves.of_mem_graph hgr).2
        let t : unitInterval := ⟨(z.val.val.val.1 - a) / (b - a),
          div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩
        refine ⟨t, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
        have h1 : a + (t : ℝ) * (b - a) = z.val.val.val.1 := by
          dsimp only [t]; rw [div_mul_cancel₀ _ (by linarith)]; ring
        refine Prod.ext h1 ?_
        change Real.sin (a + (t : ℝ) * (b - a))⁻¹ = z.val.val.val.2
        rw [h1, hy]
    let eB : unitInterval ≃ₜ B :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩) hψ_cont
    exact (Homeomorph.fixedPointProperty_iff eB).1 unitInterval_fixedPointProperty
  exact fixedPointProperty_of_union_isClosed_inter_singleton hAc hBc hcov hpA hpB hinter hAF hBF

/-- Any path in the Warsaw circle avoiding `(x₀, sin x₀⁻¹)` (with `0 < x₀ < 1/2`) that meets the
open graph tail `P₁ = {(x, sin x⁻¹) | 0 < x < x₀}` stays inside `P₁`. -/
private theorem warsawCircle_tail_pathComponent {x₀ : ℝ} (hx₀0 : 0 < x₀) (hx₀half : x₀ < 1 / 2)
    (γ : C(unitInterval, WarsawCircle))
    (hγq : ∀ t, γ t ≠ ⟨(x₀, Real.sin x₀⁻¹),
      Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨hx₀0, by linarith⟩))⟩)
    (hmeet : ∃ t, 0 < (γ t).val.1 ∧ (γ t).val.1 < x₀ ∧ -3 / 2 < (γ t).val.2) :
    ∀ t, 0 < (γ t).val.1 ∧ (γ t).val.1 < x₀ ∧ -3 / 2 < (γ t).val.2 := by
  let P₁ : Set WarsawCircle := {p | 0 < p.val.1 ∧ p.val.1 < x₀ ∧ -3 / 2 < p.val.2}
  have hP₁_open : IsOpen P₁ :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)))
  obtain ⟨t₁, ht₁⟩ := hmeet
  let T : Set unitInterval := γ ⁻¹' P₁
  have hTo : IsOpen T := hP₁_open.preimage γ.continuous
  have hTc : IsClosed T := by
    rw [← closure_subset_iff_isClosed]
    intro t ht
    obtain ⟨s, hsT, hslim⟩ := mem_closure_iff_seq_limit.1 ht
    have hγ_lim : Tendsto (fun n ↦ (γ (s n)).val) atTop (𝓝 (γ t).val) :=
      (continuous_subtype_val.comp γ.continuous).continuousAt.tendsto.comp hslim
    have hx_ge : 0 ≤ (γ t).val.1 := isClosed_Ici.mem_of_tendsto
      (continuous_fst.continuousAt.tendsto.comp hγ_lim)
      (Filter.Eventually.of_forall fun n ↦ (hsT n).1.le)
    have hx_le : (γ t).val.1 ≤ x₀ := isClosed_Iic.mem_of_tendsto
      (continuous_fst.continuousAt.tendsto.comp hγ_lim)
      (Filter.Eventually.of_forall fun n ↦ (hsT n).2.1.le)
    have hy_ge : -1 ≤ (γ t).val.2 := isClosed_Ici.mem_of_tendsto
      (continuous_snd.continuousAt.tendsto.comp hγ_lim)
      (Filter.Eventually.of_forall fun n ↦ by
        have hgr := warsawCircle_box_mem_graph (hsT n).1 ((hsT n).2.1.trans (by linarith))
          (hsT n).2.2
        change -1 ≤ (γ (s n)).val.2
        rw [(SineCurves.of_mem_graph hgr).2]
        exact Real.neg_one_le_sin _)
    have hne_x₀ : (γ t).val.1 ≠ x₀ := by
      intro hEq
      have hgr := warsawCircle_box_mem_graph (by linarith) (by linarith) (by linarith)
      have hy := (SineCurves.of_mem_graph hgr).2
      exact hγq t (Subtype.ext (Prod.ext hEq (by rw [hy, hEq])))
    have hne_0 : (γ t).val.1 ≠ 0 := by
      intro hEq
      let Ubox : Set (ℝ × ℝ) := {p | p.1 < 1 / 2 ∧ -3 / 2 < p.2}
      have hUbox_open : IsOpen Ubox :=
        (isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_const continuous_snd)
      have hpre : (fun u : unitInterval ↦ (γ u).val) ⁻¹' Ubox ∈ 𝓝 t :=
        (hUbox_open.preimage (continuous_subtype_val.comp γ.continuous)).mem_nhds
          ⟨by change (γ t).val.1 < 1 / 2; rw [hEq]; norm_num,
            by change -3 / 2 < (γ t).val.2; linarith⟩
      obtain ⟨r, hrpos, hrball⟩ := Metric.mem_nhds_iff.1 hpre
      obtain ⟨n, hnN⟩ := Metric.tendsto_atTop.1 hslim r hrpos
      have hn : s n ∈ Metric.ball t r := hnN n le_rfl
      have hseg_sub : ∀ u : unitInterval, u ∈ Icc (min t (s n)) (max t (s n)) →
          (γ u).val ∈ Ubox := fun u hu ↦ by
        apply hrball
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hdist : |(s n : ℝ) - (t : ℝ)| < r := by
          simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hn
        rw [abs_lt] at hdist
        have hmin : min (t : ℝ) (s n : ℝ) ≤ (u : ℝ) := hu.1
        have hmax : (u : ℝ) ≤ max (t : ℝ) (s n : ℝ) := hu.2
        have hlo : (t : ℝ) - r < min (t : ℝ) (s n : ℝ) := lt_min (by linarith) (by linarith)
        have hhi : max (t : ℝ) (s n : ℝ) < (t : ℝ) + r := max_lt (by linarith) (by linarith)
        constructor <;> linarith
      let seg : Path (γ t).val (γ (s n)).val :=
        { toFun := fun u ↦ (γ ⟨(1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (s n : ℝ),
            by nlinarith [u.property.1, u.property.2, t.property.1, (s n).property.1],
            by nlinarith [u.property.1, u.property.2, t.property.2, (s n).property.2]⟩).val
          continuous_toFun := (continuous_subtype_val.comp γ.continuous).comp
            (Continuous.subtype_mk (by fun_prop) _)
          source' := by simp
          target' := by simp }
      have hjoined : JoinedIn (SineCurves.warsawCircle ∩ Ubox) (γ t).val (γ (s n)).val := by
        refine ⟨seg, fun u ↦ ⟨(γ _).property, hseg_sub _ ⟨?_, ?_⟩⟩⟩
        · change min (t : ℝ) (s n : ℝ) ≤ (1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (s n : ℝ)
          nlinarith [u.property.1, u.property.2, min_le_left (t : ℝ) (s n : ℝ),
            min_le_right (t : ℝ) (s n : ℝ)]
        · change (1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (s n : ℝ) ≤ max (t : ℝ) (s n : ℝ)
          nlinarith [u.property.1, u.property.2, le_max_left (t : ℝ) (s n : ℝ),
            le_max_right (t : ℝ) (s n : ℝ)]
      have hX0 : ∀ p ∈ SineCurves.warsawCircle ∩ Ubox, 0 ≤ p.1 := by
        rintro p ⟨hpW, _⟩
        rcases hpW with (hgr | ⟨h0, _⟩) | ((⟨h0, _⟩ | ⟨hx, _⟩) | ⟨h1, _⟩)
        · exact (SineCurves.of_mem_graph hgr).1.1.le
        · rw [mem_singleton_iff.1 h0]
        · rw [mem_singleton_iff.1 h0]
        · exact hx.1
        · rw [mem_singleton_iff.1 h1]; exact zero_le_one
      have hXgr : ∀ p ∈ SineCurves.warsawCircle ∩ Ubox, 0 < p.1 → p.2 = Real.sin p.1⁻¹ := by
        rintro p ⟨hpW, hx, hy⟩ hpos
        exact (SineCurves.of_mem_graph
          (warsawCircle_box_mem_graph (p := ⟨p, hpW⟩) hpos (by linarith) hy)).2
      exact (hsT n).1.ne' (SineCurves.fst_eq_zero_of_joinedIn hX0 hXgr hjoined hEq)
    exact ⟨lt_of_le_of_ne hx_ge (Ne.symm hne_0), lt_of_le_of_ne hx_le hne_x₀, by linarith⟩
  have hTuniv : T = univ :=
    (isClopen_iff.1 ⟨hTc, hTo⟩).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨t₁, ht₁⟩)
  intro t
  have : t ∈ T := hTuniv.symm ▸ mem_univ t
  exact this

/-- A continuous self-map of the Warsaw circle sending `limitSegment` into itself has a fixed point
on `limitSegment`. -/
private theorem warsawCircle_fixedPoint_of_maps_limitSegment (f : C(WarsawCircle, WarsawCircle))
    (hL_maps : ∀ y (hy : y ∈ Icc (-1 : ℝ) 1),
      let p : WarsawCircle := ⟨(0, y), Or.inl (Or.inr ⟨rfl, hy.1, hy.2⟩)⟩
      (f p).val.1 = 0 ∧ (f p).val.2 ∈ Icc (-1 : ℝ) 1) :
    ∃ p : WarsawCircle, f p = p := by
  let g : ℝ → ℝ := fun y ↦
    let y' := max (-1) (min 1 y)
    (f ⟨(0, y'), Or.inl (Or.inr ⟨rfl, le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩)⟩).val.2 - y
  have hg_cont : Continuous g := by
    have hclamp : Continuous fun y : ℝ ↦ max (-1 : ℝ) (min 1 y) := by fun_prop
    exact ((continuous_snd.comp continuous_subtype_val).comp
      (f.continuous.comp ((continuous_const.prodMk hclamp).subtype_mk _))).sub continuous_id
  have hg_neg1 : 0 ≤ g (-1) := by
    have hcl : max (-1 : ℝ) (min 1 (-1)) = -1 := by norm_num
    have hmem := (hL_maps (-1) ⟨le_rfl, by norm_num⟩).2.1
    change (f ⟨(0, max (-1) (min 1 (-1))), _⟩).val.2 - (-1) ≥ 0
    simp only [hcl]
    linarith
  have hg_pos1 : g 1 ≤ 0 := by
    have hcl : max (-1 : ℝ) (min 1 1) = 1 := by norm_num
    have hmem := (hL_maps 1 ⟨by norm_num, le_rfl⟩).2.2
    change (f ⟨(0, max (-1) (min 1 1)), _⟩).val.2 - 1 ≤ 0
    simp only [hcl]
    linarith
  obtain ⟨y₀, hy₀, hgy₀⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
    hg_cont.continuousOn ⟨hg_pos1, hg_neg1⟩
  have hcl : max (-1 : ℝ) (min 1 y₀) = y₀ := by
    rw [min_eq_right hy₀.2, max_eq_right hy₀.1]
  let p₀ : WarsawCircle := ⟨(0, y₀), Or.inl (Or.inr ⟨rfl, hy₀⟩)⟩
  refine ⟨p₀, Subtype.ext (Prod.ext (hL_maps y₀ hy₀).1 ?_)⟩
  have h0 : (f p₀).val.2 - y₀ = 0 := by
    simpa only [g, hcl] using hgy₀
  linarith

/-- Every surjective continuous self-map of the Warsaw circle maps `limitSegment` into itself and
therefore has a fixed point on `limitSegment`. -/
private theorem warsawCircle_surj_fixedPoint (f : C(WarsawCircle, WarsawCircle))
    (hsurj : Function.Surjective f) : ∃ p : WarsawCircle, f p = p := by
  let L_arc : C(unitInterval, WarsawCircle) :=
    ⟨fun t ↦ ⟨(0, 1 - 3 * (t : ℝ)), Or.inr (Or.inl (Or.inl ⟨rfl, by
        have : (t : ℝ) ≤ 1 := t.property.2; linarith,
      by have : (0 : ℝ) ≤ t := t.property.1; linarith⟩))⟩,
      (continuous_const.prodMk (by fun_prop)).subtype_mk _⟩
  obtain ⟨δ₁, hδ₁0, hδ₁half, hLmiss⟩ := warsawCircle_path_misses_tail (f.comp L_arc)
  let x₀ : ℝ := δ₁ / 2
  have hx₀0 : 0 < x₀ := by dsimp [x₀]; linarith
  have hx₀lt : x₀ < δ₁ := by dsimp [x₀]; linarith
  have hx₀half : x₀ < 1 / 2 := by dsimp [x₀]; linarith
  let q : WarsawCircle := ⟨(x₀, Real.sin x₀⁻¹),
    Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨hx₀0, by linarith⟩))⟩
  have hL_not_q : ∀ p : WarsawCircle, p.val.1 = 0 → f p ≠ q := by
    intro p hp0 hEq
    have hy : p.val.2 ∈ Icc (-2 : ℝ) 1 := by
      rcases p.property with (hgr | ⟨_, hy⟩) | ((⟨_, hy⟩ | ⟨_, hm2⟩) | ⟨h1, _⟩)
      · exact ((SineCurves.of_mem_graph hgr).1.1.ne' hp0).elim
      · exact ⟨by linarith [hy.1], hy.2⟩
      · exact hy
      · have : p.val.2 = -2 := hm2; exact ⟨by linarith, by linarith⟩
      · have : p.val.1 = 1 := h1; linarith
    let t : unitInterval := ⟨(1 - p.val.2) / 3, by linarith [hy.2], by linarith [hy.1]⟩
    have htEq : L_arc t = p := Subtype.ext (Prod.ext hp0.symm (by dsimp [L_arc, t]; ring))
    have hq_hit : f (L_arc t) = q := by rw [htEq]; exact hEq
    apply hLmiss t
    change 0 < (f (L_arc t)).val.1 ∧ (f (L_arc t)).val.1 < δ₁ ∧ -3 / 2 < (f (L_arc t)).val.2
    rw [hq_hit]
    exact ⟨hx₀0, hx₀lt, by linarith [Real.neg_one_le_sin x₀⁻¹]⟩
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      ∀ p : WarsawCircle, p.val.1 < ε → -3 / 2 < p.val.2 → f p ≠ q := by
    by_contra h
    push Not at h
    have hseq : ∀ n : ℕ, ∃ p : WarsawCircle,
        p.val.1 < 1 / ((n : ℝ) + 3) ∧ -3 / 2 < p.val.2 ∧ f p = q := fun n ↦
      h (1 / ((n : ℝ) + 3)) (by positivity) (by
        have : (2 : ℝ) < (n : ℝ) + 3 := by linarith
        exact one_div_lt_one_div_of_lt (by norm_num) this)
    let p : ℕ → WarsawCircle := fun n ↦ (hseq n).choose
    have hp : ∀ n, (p n).val.1 < 1 / ((n : ℝ) + 3) ∧ -3 / 2 < (p n).val.2 ∧ f (p n) = q :=
      fun n ↦ (hseq n).choose_spec
    obtain ⟨p₀, -, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq (x := p) (fun _ ↦ trivial)
    have hfst_lim : Tendsto (fun k ↦ (p (φ k)).val.1) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ ?_) (fun k ↦ (hp (φ k)).1.le) ?_
      · rcases (p (φ k)).property with (hgr | ⟨h0, _⟩) | ((⟨h0, _⟩ | ⟨hx, _⟩) | ⟨h1, _⟩)
        · exact (SineCurves.of_mem_graph hgr).1.1.le
        · rw [mem_singleton_iff.1 h0]
        · rw [mem_singleton_iff.1 h0]
        · exact hx.1
        · rw [mem_singleton_iff.1 h1]; exact zero_le_one
      · exact (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
    have hp₀_fst : p₀.val.1 = 0 :=
      tendsto_nhds_unique
        ((continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hφ_lim) hfst_lim
    have hfp₀ : f p₀ = q :=
      tendsto_nhds_unique (f.continuous.continuousAt.tendsto.comp hφ_lim)
        (by
          have hconst : (f ∘ p ∘ φ) = fun _ ↦ q := funext fun k ↦ (hp (φ k)).2.2
          rw [hconst]; exact tendsto_const_nhds)
    exact hL_not_q p₀ hp₀_fst hfp₀
  obtain ⟨ε, hε0, hεhalf, hU_not_q⟩ := hex_eps
  let P₁ : Set WarsawCircle := {p | 0 < p.val.1 ∧ p.val.1 < x₀ ∧ -3 / 2 < p.val.2}
  let Gε : Set WarsawCircle := {p | 0 < p.val.1 ∧ p.val.1 < ε ∧ -3 / 2 < p.val.2}
  have hGε_path : ∀ a ∈ Gε, ∀ b ∈ Gε, ∃ γ : C(unitInterval, WarsawCircle),
      γ 0 = a ∧ γ 1 = b ∧ ∀ t, γ t ∈ Gε := by
    rintro a ha b hb
    let x : unitInterval → ℝ := fun t ↦ (1 - (t : ℝ)) * a.val.1 + (t : ℝ) * b.val.1
    have hx_pos : ∀ t : unitInterval, 0 < x t := fun t ↦ by
      have ht0 : (0 : ℝ) ≤ t := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      have hm : 0 < min a.val.1 b.val.1 := lt_min ha.1 hb.1
      have h1 : min a.val.1 b.val.1 ≤ a.val.1 := min_le_left _ _
      have h2 : min a.val.1 b.val.1 ≤ b.val.1 := min_le_right _ _
      dsimp only [x]; nlinarith
    have hx_lt : ∀ t : unitInterval, x t < ε := fun t ↦ by
      have ht0 : (0 : ℝ) ≤ t := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      have hm : max a.val.1 b.val.1 < ε := max_lt ha.2.1 hb.2.1
      have h1 : a.val.1 ≤ max a.val.1 b.val.1 := le_max_left _ _
      have h2 : b.val.1 ≤ max a.val.1 b.val.1 := le_max_right _ _
      dsimp only [x]; nlinarith
    have hx_cont : Continuous x := by dsimp only [x]; fun_prop
    refine ⟨⟨fun t ↦ ⟨(x t, Real.sin (x t)⁻¹),
        Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨hx_pos t, (hx_lt t).le.trans (by linarith)⟩))⟩,
        (hx_cont.prodMk (Real.continuous_sin.comp
          (hx_cont.inv₀ fun t ↦ (hx_pos t).ne'))).subtype_mk _⟩,
      Subtype.ext (Prod.ext (by simp [x]) (by
        have hx0 : x 0 = a.val.1 := by simp [x]
        change Real.sin (x 0)⁻¹ = a.val.2
        rw [hx0]
        exact (SineCurves.of_mem_graph
          (warsawCircle_box_mem_graph ha.1 (ha.2.1.trans (by linarith)) ha.2.2)).2.symm)),
      Subtype.ext (Prod.ext (by simp [x]) (by
        have hx1 : x 1 = b.val.1 := by simp [x]
        change Real.sin (x 1)⁻¹ = b.val.2
        rw [hx1]
        exact (SineCurves.of_mem_graph
          (warsawCircle_box_mem_graph hb.1 (hb.2.1.trans (by linarith)) hb.2.2)).2.symm)),
      fun t ↦ ⟨hx_pos t, hx_lt t, by
        change -3 / 2 < Real.sin (x t)⁻¹; linarith [Real.neg_one_le_sin (x t)⁻¹]⟩⟩
  have hGε_sub_P₁ : ∀ p ∈ Gε, f p ∈ P₁ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨p₁, hp₁, hfp₁⟩ := hnot
    have hGε_disj : ∀ p ∈ Gε, f p ∉ P₁ := by
      intro p hp hfp
      obtain ⟨γ, hγ0, hγ1, hγG⟩ := hGε_path p hp p₁ hp₁
      have h1 := warsawCircle_tail_pathComponent hx₀0 hx₀half (f.comp γ)
        (fun t ↦ hU_not_q (γ t) (hγG t).2.1 (hγG t).2.2)
        ⟨0, by simpa only [ContinuousMap.comp_apply, hγ0, P₁, mem_ofPred_eq] using hfp⟩ 1
      exact hfp₁ (by simpa only [ContinuousMap.comp_apply, hγ1, P₁, mem_ofPred_eq] using h1)
    obtain ⟨α, hα⟩ := warsawCircle_compl_tail_image_I hε0 (by linarith)
    obtain ⟨η, hη0, -, hα_miss⟩ := warsawCircle_path_misses_tail (f.comp α)
    let x' : ℝ := min x₀ η / 2
    have hx'0 : 0 < x' := by dsimp [x']; positivity
    have hx'x₀ : x' < x₀ := by have := min_le_left x₀ η; dsimp [x']; linarith
    have hx'η : x' < η := by have := min_le_right x₀ η; dsimp [x']; linarith
    let w : WarsawCircle := ⟨(x', Real.sin x'⁻¹),
      Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨hx'0, by linarith⟩))⟩
    obtain ⟨u, hu⟩ := hsurj w
    have hwP₁ : w ∈ P₁ := ⟨hx'0, hx'x₀, by linarith [Real.neg_one_le_sin x'⁻¹]⟩
    have hu_not_Gε : u ∉ Gε := fun huG ↦ hGε_disj u huG (hu ▸ hwP₁)
    obtain ⟨t, ht⟩ := hα u hu_not_Gε
    apply hα_miss t
    change 0 < (f (α t)).val.1 ∧ (f (α t)).val.1 < η ∧ -3 / 2 < (f (α t)).val.2
    rw [ht, hu]
    exact ⟨hx'0, hx'η, by linarith [Real.neg_one_le_sin x'⁻¹]⟩
  refine warsawCircle_fixedPoint_of_maps_limitSegment f fun y hy ↦ ?_
  let p : WarsawCircle := ⟨(0, y), Or.inl (Or.inr ⟨rfl, hy⟩)⟩
  have hp_cl : p ∈ closure Gε := by
    rw [mem_closure_iff_seq_limit]
    have hseq : ∀ n : ℕ, ∃ x ∈ Ioo (0 : ℝ) (min ε (1 / ((n : ℝ) + 1))), Real.sin x⁻¹ = y := by
      intro n
      have hpos : 0 < min ε (1 / ((n : ℝ) + 1)) := lt_min hε0 (by positivity)
      obtain ⟨k, hk⟩ := exists_nat_gt ((min ε (1 / ((n : ℝ) + 1)))⁻¹ / (2 * Real.pi))
      let θ : ℝ := Real.arcsin y + 2 * ((k : ℝ) + 1) * Real.pi
      have hθ_gt : (min ε (1 / ((n : ℝ) + 1)))⁻¹ < θ := by
        have h1 : (min ε (1 / ((n : ℝ) + 1)))⁻¹ < (k : ℝ) * (2 * Real.pi) :=
          (div_lt_iff₀ (by positivity)).1 hk
        have h2 : -(Real.pi / 2) ≤ Real.arcsin y := Real.neg_pi_div_two_le_arcsin y
        linarith [Real.pi_pos]
      have hθ_pos : 0 < θ := (inv_pos.2 hpos).trans hθ_gt
      refine ⟨θ⁻¹, ⟨inv_pos.2 hθ_pos, ?_⟩, ?_⟩
      · simpa using inv_strictAnti₀ (inv_pos.2 hpos) hθ_gt
      · rw [inv_inv]
        dsimp only [θ]
        have heq : Real.arcsin y + 2 * ((k : ℝ) + 1) * Real.pi =
            Real.arcsin y + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hy.1 hy.2]
    refine ⟨fun n ↦ ⟨((hseq n).choose, y), Or.inl (Or.inl (by
      have hsin : Real.sin (hseq n).choose⁻¹ = y := (hseq n).choose_spec.2
      have hmem := SineCurves.mk_mem_graph ⟨(hseq n).choose_spec.1.1,
        (hseq n).choose_spec.1.2.le.trans ((min_le_left _ _).trans (by linarith))⟩
      rwa [hsin] at hmem))⟩,
      fun n ↦ ⟨(hseq n).choose_spec.1.1, (hseq n).choose_spec.1.2.trans_le (min_le_left _ _),
        by linarith [hy.1]⟩, ?_⟩
    rw [tendsto_subtype_rng]
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    refine squeeze_zero (fun n ↦ (hseq n).choose_spec.1.1.le)
      (fun n ↦ (hseq n).choose_spec.1.2.le.trans (min_le_right _ _)) ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hfp_cl : f p ∈ closure P₁ :=
    closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hGε_sub_P₁ z hz)
      (image_closure_subset_closure_image f.continuous (mem_image_of_mem f hp_cl))
  obtain ⟨s, hsP₁, hslim⟩ := mem_closure_iff_seq_limit.1 hfp_cl
  have hval_lim : Tendsto (fun n ↦ (s n).val) atTop (𝓝 (f p).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hslim
  have hfst_ge : 0 ≤ (f p).val.1 := isClosed_Ici.mem_of_tendsto
    (continuous_fst.continuousAt.tendsto.comp hval_lim)
    (Filter.Eventually.of_forall fun n ↦ (hsP₁ n).1.le)
  have hfst_le : (f p).val.1 ≤ x₀ := isClosed_Iic.mem_of_tendsto
    (continuous_fst.continuousAt.tendsto.comp hval_lim)
    (Filter.Eventually.of_forall fun n ↦ (hsP₁ n).2.1.le)
  have hsnd_mem : (f p).val.2 ∈ Icc (-1 : ℝ) 1 := isClosed_Icc.mem_of_tendsto
    (continuous_snd.continuousAt.tendsto.comp hval_lim)
    (Filter.Eventually.of_forall fun n ↦ by
      have hgr := warsawCircle_box_mem_graph (hsP₁ n).1 ((hsP₁ n).2.1.trans (by linarith))
        (hsP₁ n).2.2
      change (s n).val.2 ∈ Icc (-1 : ℝ) 1
      rw [(SineCurves.of_mem_graph hgr).2]
      exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  refine ⟨le_antisymm ?_ hfst_ge, hsnd_mem⟩
  by_contra hpos
  push Not at hpos
  let t : unitInterval := ⟨(1 - y) / 3, by linarith [hy.2], by linarith [hy.1]⟩
  have htEq : L_arc t = p := Subtype.ext (Prod.ext rfl (by dsimp [L_arc, t]; ring))
  apply hLmiss t
  change 0 < (f (L_arc t)).val.1 ∧ (f (L_arc t)).val.1 < δ₁ ∧ -3 / 2 < (f (L_arc t)).val.2
  rw [htEq]
  exact ⟨hpos, hfst_le.trans_lt hx₀lt, by linarith [hsnd_mem.1]⟩

/-- The image of a closed subinterval `[a, b] ⊆ [0, 1]` under a continuous injective map into a
Hausdorff space has the fixed-point property. -/
private theorem fixedPointProperty_image_Icc_of_injective {X : Type*} [TopologicalSpace X]
    [T2Space X] (g : C(unitInterval, X)) (hg : Function.Injective g)
    {a b : unitInterval} (hab : (a : ℝ) < b) :
    FixedPointProperty (g '' Icc a b : Set X) := by
  have ha0 : (0 : ℝ) ≤ a := a.property.1
  have hb1 : (b : ℝ) ≤ 1 := b.property.2
  let u : unitInterval → unitInterval := fun s ↦
    ⟨(a : ℝ) + (s : ℝ) * ((b : ℝ) - (a : ℝ)),
      by have := s.property.1; nlinarith,
      by have := s.property.2; nlinarith⟩
  have hu_mem : ∀ s : unitInterval, u s ∈ Icc a b := fun s ↦
    ⟨by change (a : ℝ) ≤ (a : ℝ) + (s : ℝ) * ((b : ℝ) - (a : ℝ))
        have := s.property.1; nlinarith,
     by change (a : ℝ) + (s : ℝ) * ((b : ℝ) - (a : ℝ)) ≤ (b : ℝ)
        have := s.property.2; nlinarith⟩
  let ψ : unitInterval → (g '' Icc a b : Set X) := fun s ↦ ⟨g (u s), ⟨u s, hu_mem s, rfl⟩⟩
  have hψ_cont : Continuous ψ := by
    have hu_cont : Continuous u :=
      Continuous.subtype_mk
        (continuous_const.add (continuous_subtype_val.mul continuous_const)) _
    exact (g.continuous.comp hu_cont).subtype_mk _
  have hψ_inj : Function.Injective ψ := fun s₁ s₂ hEq ↦ by
    have h1 := congrArg Subtype.val (hg (congrArg Subtype.val hEq))
    change (a : ℝ) + (s₁ : ℝ) * ((b : ℝ) - (a : ℝ)) =
      (a : ℝ) + (s₂ : ℝ) * ((b : ℝ) - (a : ℝ)) at h1
    exact Subtype.ext (by nlinarith)
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨v, ⟨hv1, hv2⟩, hvEq⟩ := z.property
    have hv1' : (a : ℝ) ≤ (v : ℝ) := hv1
    have hv2' : (v : ℝ) ≤ (b : ℝ) := hv2
    let s : unitInterval := ⟨((v : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)),
      div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    refine ⟨s, Subtype.ext ?_⟩
    have huv : u s = v := by
      apply Subtype.ext
      change (a : ℝ) + ((v : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) * ((b : ℝ) - (a : ℝ)) = (v : ℝ)
      rw [div_mul_cancel₀ _ (by linarith)]; ring
    change g (u s) = z.val
    rw [huv, hvEq]
  let e : unitInterval ≃ₜ (g '' Icc a b : Set X) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩) hψ_cont
  exact (Homeomorph.fixedPointProperty_iff e).1 unitInterval_fixedPointProperty

/-- The closed right tail `{(x, sin x⁻¹) | c ≤ x ≤ 1}` combined with the lower closing arc in the
Warsaw circle has the fixed-point property. -/
private theorem warsawCircle_lowerArc_union_graphTail_fpp {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    FixedPointProperty {p : WarsawCircle |
      p.val ∈ range warsawLowerArcParam ∨ (p.val ∈ SineCurves.graph ∧ c ≤ p.val.1)} := by
  let S : Set WarsawCircle :=
    {p | p.val ∈ range warsawLowerArcParam ∨ (p.val ∈ SineCurves.graph ∧ c ≤ p.val.1)}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed (range warsawLowerArcParam) :=
      (isCompact_range warsawLowerArcParam.continuous).isClosed
    have h2 : IsClosed {p : ℝ × ℝ | p ∈ SineCurves.closedSineCurve ∧ c ≤ p.1} :=
      SineCurves.isClosed_closedSineCurve.inter (isClosed_le continuous_const continuous_fst)
    have hEq : S = Subtype.val ⁻¹'
        (range warsawLowerArcParam ∪ {p | p ∈ SineCurves.closedSineCurve ∧ c ≤ p.1}) := by
      ext z; simp only [S, mem_ofPred_eq, mem_preimage, mem_union]
      refine or_congr_right ⟨fun ⟨hgr, hle⟩ ↦ ⟨Or.inl hgr, hle⟩, fun ⟨hcl, hle⟩ ↦ ?_⟩
      rcases hcl with hgr | ⟨h0, _⟩
      · exact ⟨hgr, hle⟩
      · have : z.val.1 = 0 := h0; linarith
    rw [hEq]; exact (h1.union h2).preimage continuous_subtype_val
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp hS_closed.isCompact
  let B₁ : Set S := {z | z.val.val ∈ range warsawLowerArcParam}
  let B₂ : Set S := {z | z.val.val ∈ SineCurves.graph ∧ c ≤ z.val.val.1}
  have hB₁c : IsClosed B₁ :=
    (isCompact_range warsawLowerArcParam.continuous).isClosed.preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  have hB₂c : IsClosed B₂ := by
    have hEq : B₂ = (fun z : S ↦ z.val.val) ⁻¹'
        {p : ℝ × ℝ | p ∈ SineCurves.closedSineCurve ∧ c ≤ p.1} := by
      ext z; simp only [B₂, mem_ofPred_eq, mem_preimage]
      refine ⟨fun ⟨hgr, hle⟩ ↦ ⟨Or.inl hgr, hle⟩, fun ⟨hcl, hle⟩ ↦ ?_⟩
      rcases hcl with hgr | ⟨h0, _⟩
      · exact ⟨hgr, hle⟩
      · have : z.val.val.1 = 0 := h0; linarith
    rw [hEq]
    exact (SineCurves.isClosed_closedSineCurve.inter
      (isClosed_le continuous_const continuous_fst)).preimage
        (continuous_subtype_val.comp continuous_subtype_val)
  have hBcov : B₁ ∪ B₂ = univ := eq_univ_of_forall fun z ↦ z.property
  let p₁W : WarsawCircle := ⟨(1, Real.sin 1),
    Or.inl (Or.inl (by simpa using SineCurves.mk_mem_graph ⟨zero_lt_one, le_rfl⟩))⟩
  let p₁ : S := ⟨p₁W, Or.inr ⟨by simpa using SineCurves.mk_mem_graph ⟨zero_lt_one, le_rfl⟩, hc1.le⟩⟩
  have hp₁B₁ : p₁ ∈ B₁ := by
    change (1, Real.sin 1) ∈ range warsawLowerArcParam
    rw [range_warsawLowerArcParam]
    exact Or.inr ⟨rfl, by linarith [Real.neg_one_le_sin 1], le_rfl⟩
  have hp₁B₂ : p₁ ∈ B₂ := ⟨by simpa using SineCurves.mk_mem_graph ⟨zero_lt_one, le_rfl⟩, hc1.le⟩
  have hBinter : B₁ ∩ B₂ = {p₁} := by
    ext z; simp only [B₁, B₂, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hlow, hgr, _⟩
      rw [range_warsawLowerArcParam] at hlow
      obtain ⟨⟨hx0, _⟩, hy⟩ := SineCurves.of_mem_graph hgr
      rcases hlow with (⟨h0, _⟩ | ⟨_, hm2⟩) | ⟨h1, _⟩
      · have : z.val.val.1 = 0 := h0; linarith
      · have : z.val.val.2 = -2 := hm2; rw [hy] at this
        linarith [Real.neg_one_le_sin z.val.val.1⁻¹]
      · have hx : z.val.val.1 = 1 := h1
        exact Subtype.ext (Subtype.ext (Prod.ext hx (by simpa [hx] using hy)))
    · rintro rfl; exact ⟨hp₁B₁, hp₁B₂⟩
  have hB₁F : FixedPointProperty B₁ := by
    have hmemW : ∀ t : unitInterval, warsawLowerArcParam t ∈ SineCurves.warsawCircle := fun t ↦ by
      rcases (range_warsawLowerArcParam ▸ mem_range_self t) with
        (⟨h0, hy1, hy2⟩ | hbot) | hright
      · exact Or.inr (Or.inl (Or.inl ⟨h0, hy1, by linarith⟩))
      · exact Or.inr (Or.inl (Or.inr hbot))
      · exact Or.inr (Or.inr hright)
    let ψ₁ : unitInterval → B₁ := fun t ↦
      ⟨⟨⟨warsawLowerArcParam t, hmemW t⟩, Or.inl (mem_range_self t)⟩, mem_range_self t⟩
    have hψ₁_cont : Continuous ψ₁ :=
      ((warsawLowerArcParam.continuous.subtype_mk hmemW).subtype_mk _).subtype_mk _
    have hψ₁_inj : Function.Injective ψ₁ := fun s t hEq ↦
      warsawLowerArcParam_injective (congrArg (fun z : B₁ ↦ z.val.val.val) hEq)
    have hψ₁_surj : Function.Surjective ψ₁ := fun z ↦ by
      obtain ⟨t, ht⟩ := z.property
      exact ⟨t, Subtype.ext (Subtype.ext (Subtype.ext ht))⟩
    let e₁ : unitInterval ≃ₜ B₁ :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ₁ ⟨hψ₁_inj, hψ₁_surj⟩) hψ₁_cont
    exact (Homeomorph.fixedPointProperty_iff e₁).1 unitInterval_fixedPointProperty
  have hB₂F : FixedPointProperty B₂ := by
    let ψ₂ : unitInterval → B₂ := fun t ↦
      let x := c + (t : ℝ) * (1 - c)
      have ht0 : (0 : ℝ) ≤ t := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      have hx0 : 0 < x := by dsimp [x]; nlinarith
      have hx1 : x ≤ 1 := by dsimp [x]; nlinarith
      have hxc : c ≤ x := by dsimp [x]; nlinarith
      ⟨⟨⟨(x, Real.sin x⁻¹), Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨hx0, hx1⟩))⟩,
        Or.inr ⟨SineCurves.mk_mem_graph ⟨hx0, hx1⟩, hxc⟩⟩,
        ⟨SineCurves.mk_mem_graph ⟨hx0, hx1⟩, hxc⟩⟩
    have hψ₂_cont : Continuous ψ₂ := by
      have hx_cont : Continuous fun t : unitInterval ↦ c + (t : ℝ) * (1 - c) := by fun_prop
      have hx_ne : ∀ t : unitInterval, c + (t : ℝ) * (1 - c) ≠ 0 := fun t ↦ by
        have ht0 : (0 : ℝ) ≤ t := t.property.1
        exact (show 0 < c + (t : ℝ) * (1 - c) by nlinarith).ne'
      exact (((hx_cont.prodMk (Real.continuous_sin.comp (hx_cont.inv₀ hx_ne))).subtype_mk _
        |>.subtype_mk _).subtype_mk _)
    have hψ₂_inj : Function.Injective ψ₂ := fun s t hEq ↦ by
      have h1 := congrArg (fun z : B₂ ↦ z.val.val.val.1) hEq
      change c + (s : ℝ) * (1 - c) = c + (t : ℝ) * (1 - c) at h1
      exact Subtype.ext (by nlinarith)
    have hψ₂_surj : Function.Surjective ψ₂ := fun z ↦ by
      obtain ⟨hgr, hge⟩ := z.property
      obtain ⟨⟨_, hx1⟩, hy⟩ := SineCurves.of_mem_graph hgr
      let t : unitInterval := ⟨(z.val.val.val.1 - c) / (1 - c),
        div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      refine ⟨t, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      have h1 : c + (t : ℝ) * (1 - c) = z.val.val.val.1 := by
        dsimp only [t]; rw [div_mul_cancel₀ _ (by linarith)]; ring
      refine Prod.ext h1 ?_
      change Real.sin (c + (t : ℝ) * (1 - c))⁻¹ = z.val.val.val.2
      rw [h1, hy]
    let e₂ : unitInterval ≃ₜ B₂ :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ₂ ⟨hψ₂_inj, hψ₂_surj⟩) hψ₂_cont
    exact (Homeomorph.fixedPointProperty_iff e₂).1 unitInterval_fixedPointProperty
  exact fixedPointProperty_of_union_isClosed_inter_singleton
    hB₁c hB₂c hBcov hp₁B₁ hp₁B₂ hBinter hB₁F hB₂F

/-- A self-map of the Warsaw circle missing an open arc of the graph `{(x, sin x⁻¹) | b < x < c}`
has a fixed point. -/
private theorem warsawCircle_fixedPoint_of_miss_graph_interval (f : C(WarsawCircle, WarsawCircle))
    {b c : ℝ} (hb0 : 0 < b) (hbc : b < c) (hc1 : c < 1)
    (hmiss : ∀ p : WarsawCircle, ¬(b < (f p).val.1 ∧ (f p).val.1 < c ∧ -3 / 2 < (f p).val.2)) :
    ∃ p : WarsawCircle, f p = p := by
  let M : Set WarsawCircle := {p | ¬(b < p.val.1 ∧ p.val.1 < c ∧ -3 / 2 < p.val.2)}
  have hM_closed : IsClosed M :=
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).inter
        (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)))).isClosed_compl
  have hrange_sub : range f ⊆ M := by rintro _ ⟨p, rfl⟩; exact hmiss p
  have _ : CompactSpace M := isCompact_iff_compactSpace.mp hM_closed.isCompact
  let A : Set M :=
    {z | z.val.val ∈ SineCurves.limitSegment ∨ (z.val.val ∈ SineCurves.graph ∧ z.val.val.1 ≤ b)}
  let B : Set M :=
    {z | z.val.val ∈ range warsawLowerArcParam ∨ (z.val.val ∈ SineCurves.graph ∧ c ≤ z.val.val.1)}
  have hAc : IsClosed A := by
    have hEq : A = {z : M | z.val.val ∈ SineCurves.closedSineCurve ∧ z.val.val.1 ≤ b} := by
      ext z; simp only [A, mem_ofPred_eq]
      constructor
      · rintro (hl | ⟨hgr, hle⟩)
        · exact ⟨Or.inr hl, by have : z.val.val.1 = 0 := hl.1; linarith⟩
        · exact ⟨Or.inl hgr, hle⟩
      · rintro ⟨hgr | hl, hle⟩
        · exact Or.inr ⟨hgr, hle⟩
        · exact Or.inl hl
    rw [hEq]
    exact (SineCurves.isClosed_closedSineCurve.preimage
      (continuous_subtype_val.comp continuous_subtype_val)).inter
      (isClosed_le (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        continuous_const)
  have hBc : IsClosed B := by
    have h1 : IsClosed (range warsawLowerArcParam) :=
      (isCompact_range warsawLowerArcParam.continuous).isClosed
    have h2 : IsClosed {p : ℝ × ℝ | p ∈ SineCurves.closedSineCurve ∧ c ≤ p.1} :=
      SineCurves.isClosed_closedSineCurve.inter (isClosed_le continuous_const continuous_fst)
    have hEq : B = (Subtype.val ∘ Subtype.val) ⁻¹'
        (range warsawLowerArcParam ∪ {p | p ∈ SineCurves.closedSineCurve ∧ c ≤ p.1}) := by
      ext z
      simp only [B, mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_union]
      refine or_congr_right ⟨fun ⟨hgr, hle⟩ ↦ ⟨Or.inl hgr, hle⟩, fun ⟨hcl, hle⟩ ↦ ?_⟩
      rcases hcl with hgr | ⟨h0, _⟩
      · exact ⟨hgr, hle⟩
      · have : z.val.val.1 = 0 := h0; linarith
    rw [hEq]
    exact (h1.union h2).preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hcov : A ∪ B = univ := eq_univ_of_forall fun z ↦ by
    rcases z.val.property with (hgr | hl) | ((⟨h0, hy1, hy2⟩ | hbot) | hright)
    · by_cases hle : z.val.val.1 ≤ b
      · exact Or.inl (Or.inr ⟨hgr, hle⟩)
      · have hge : c ≤ z.val.val.1 := by
          by_contra hlt
          obtain ⟨_, hy⟩ := SineCurves.of_mem_graph hgr
          exact z.property ⟨lt_of_not_ge hle, lt_of_not_ge hlt,
            by rw [hy]; linarith [Real.neg_one_le_sin z.val.val.1⁻¹]⟩
        exact Or.inr (Or.inr ⟨hgr, hge⟩)
    · exact Or.inl (Or.inl hl)
    · by_cases hy : -1 ≤ z.val.val.2
      · exact Or.inl (Or.inl ⟨h0, hy, hy2⟩)
      · exact Or.inr (Or.inl (range_warsawLowerArcParam ▸
          Or.inl (Or.inl ⟨h0, hy1, le_of_not_ge hy⟩)))
    · exact Or.inr (Or.inl (range_warsawLowerArcParam ▸ Or.inl (Or.inr hbot)))
    · exact Or.inr (Or.inl (range_warsawLowerArcParam ▸ Or.inr hright))
  let p₀W : WarsawCircle := ⟨(0, -1), Or.inl (Or.inr ⟨rfl, le_rfl, by norm_num⟩)⟩
  have hp₀M : p₀W ∈ M := fun ⟨h1, _, _⟩ ↦ by change b < (0 : ℝ) at h1; linarith
  let p₀ : M := ⟨p₀W, hp₀M⟩
  have hp₀A : p₀ ∈ A := Or.inl ⟨rfl, le_rfl, by norm_num⟩
  have hp₀B : p₀ ∈ B := Or.inl (range_warsawLowerArcParam ▸
    Or.inl (Or.inl ⟨rfl, by norm_num, le_rfl⟩))
  have hinter : A ∩ B = {p₀} := by
    ext z
    simp only [A, B, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hzA, hzB⟩
      rcases hzA with ⟨h0, hy1, hy2⟩ | ⟨hgr, hle⟩
      · rcases hzB with hlow | ⟨_, hge⟩
        · rw [range_warsawLowerArcParam] at hlow
          rcases hlow with (⟨_, _, hy2'⟩ | ⟨_, hm2⟩) | ⟨h1, _⟩
          · exact Subtype.ext (Subtype.ext (Prod.ext h0 (le_antisymm hy2' hy1)))
          · have : z.val.val.2 = -2 := hm2; linarith
          · have : z.val.val.1 = 0 := h0; have : z.val.val.1 = 1 := h1; linarith
        · have : z.val.val.1 = 0 := h0; linarith
      · rcases hzB with hlow | ⟨_, hge⟩
        · rw [range_warsawLowerArcParam] at hlow
          obtain ⟨⟨hx0, _⟩, hy⟩ := SineCurves.of_mem_graph hgr
          rcases hlow with (⟨h0, _⟩ | ⟨_, hm2⟩) | ⟨h1, _⟩
          · have : z.val.val.1 = 0 := h0; linarith
          · have : z.val.val.2 = -2 := hm2; rw [hy] at this
            linarith [Real.neg_one_le_sin z.val.val.1⁻¹]
          · have : z.val.val.1 = 1 := h1; linarith
        · linarith
    · rintro rfl; exact ⟨hp₀A, hp₀B⟩
  have hAF : FixedPointProperty A := by
    let S := {p : WarsawCircle |
      p.val ∈ SineCurves.limitSegment ∨ (p.val ∈ SineCurves.graph ∧ p.val.1 ≤ b)}
    have hSsub : S ⊆ M := fun p hp ⟨h1, _, _⟩ ↦ by
      rcases hp with ⟨h0, _⟩ | ⟨_, hle⟩
      · have : p.val.1 = 0 := h0; linarith
      · linarith
    let eA : S ≃ₜ A :=
      { toFun := fun z ↦ ⟨⟨z.val, hSsub z.property⟩, z.property⟩
        invFun := fun z ↦ ⟨z.val.val, z.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          (continuous_subtype_val.subtype_mk (fun z : S ↦ hSsub z.property)).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact (Homeomorph.fixedPointProperty_iff eA).1
      (warsawCircle_scaled_closedSineCurve_fpp hb0 (hbc.le.trans hc1.le))
  have hBF : FixedPointProperty B := by
    let S := {p : WarsawCircle |
      p.val ∈ range warsawLowerArcParam ∨ (p.val ∈ SineCurves.graph ∧ c ≤ p.val.1)}
    have hSsub : S ⊆ M := fun p hp ⟨h1, h2, h3⟩ ↦ by
      rcases hp with hlow | ⟨_, hge⟩
      · rw [range_warsawLowerArcParam] at hlow
        rcases hlow with (⟨h0, _⟩ | ⟨_, hm2⟩) | ⟨h1', _⟩
        · have : p.val.1 = 0 := h0; linarith
        · have : p.val.2 = -2 := hm2; linarith
        · have : p.val.1 = 1 := h1'; linarith
      · linarith
    let eB : S ≃ₜ B :=
      { toFun := fun z ↦ ⟨⟨z.val, hSsub z.property⟩, z.property⟩
        invFun := fun z ↦ ⟨z.val.val, z.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          (continuous_subtype_val.subtype_mk (fun z : S ↦ hSsub z.property)).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact (Homeomorph.fixedPointProperty_iff eB).1
      (warsawCircle_lowerArc_union_graphTail_fpp (hb0.trans hbc) hc1)
  have hMF : FixedPointProperty M :=
    fixedPointProperty_of_union_isClosed_inter_singleton hAc hBc hcov hp₀A hp₀B hinter hAF hBF
  let fM : M → M := fun z ↦ ⟨f z.val, hrange_sub (mem_range_self z.val)⟩
  obtain ⟨z, hz⟩ := hMF.out fM ((f.continuous.comp continuous_subtype_val).subtype_mk _)
  exact ⟨z.val, congrArg Subtype.val hz⟩

/-- A self-map of the Warsaw circle missing an open subarc `lowW '' (t₁, t₂)` of the lower closing
arc has a fixed point. -/
private theorem warsawCircle_fixedPoint_of_miss_lower_arc (f : C(WarsawCircle, WarsawCircle))
    (lowW : C(unitInterval, WarsawCircle))
    (hlow_val : ∀ t, (lowW t).val = warsawLowerArcParam t)
    {t₁ t₂ : unitInterval} (ht₁0 : (0 : ℝ) < t₁) (ht₁t₂ : (t₁ : ℝ) < t₂) (ht₂1 : (t₂ : ℝ) < 1)
    (hmiss : ∀ (p : WarsawCircle) (s : unitInterval),
      lowW s = f p → s ≤ t₁ ∨ t₂ ≤ s) :
    ∃ p : WarsawCircle, f p = p := by
  have hlow0 : warsawLowerArcParam 0 = (0, -1) := by
    change (if (0 : ℝ) ≤ 1 / 3 then ((0 : ℝ), -1 - 3 * 0) else _) = _; norm_num
  have hlow1 : warsawLowerArcParam 1 = (1, Real.sin 1) := by
    change (if (1 : ℝ) ≤ 1 / 3 then _ else if (1 : ℝ) ≤ 2 / 3 then _ else _) = _; norm_num
  let M : Set WarsawCircle :=
    {p | p.val ∈ SineCurves.closedSineCurve} ∪ (lowW '' Icc 0 t₁) ∪ (lowW '' Icc t₂ 1)
  have hM_closed : IsClosed M :=
    ((SineCurves.isClosed_closedSineCurve.preimage continuous_subtype_val).union
      ((isCompact_Icc.image lowW.continuous).isClosed)).union
      ((isCompact_Icc.image lowW.continuous).isClosed)
  have hrange_sub : range f ⊆ M := by
    rintro _ ⟨p, rfl⟩
    by_cases hcl : (f p).val ∈ SineCurves.closedSineCurve
    · exact Or.inl (Or.inl hcl)
    · have hlow : (f p).val ∈ range warsawLowerArcParam := by
        rw [range_warsawLowerArcParam]
        rcases (f p).property with hcl' | ((⟨h0, hy1, hy2⟩ | hbot) | hright)
        · exact (hcl hcl').elim
        · by_cases hy : -1 ≤ (f p).val.2
          · exact (hcl (Or.inr ⟨h0, hy, hy2⟩)).elim
          · exact Or.inl (Or.inl ⟨h0, hy1, le_of_not_ge hy⟩)
        · exact Or.inl (Or.inr hbot)
        · exact Or.inr hright
      obtain ⟨s, hs⟩ := hlow
      have hsEq : lowW s = f p := Subtype.ext ((hlow_val s).trans hs)
      rcases hmiss p s hsEq with h1 | h2
      · exact Or.inl (Or.inr ⟨s, ⟨bot_le, h1⟩, hsEq⟩)
      · exact Or.inr ⟨s, ⟨h2, le_top⟩, hsEq⟩
  have _ : CompactSpace M := isCompact_iff_compactSpace.mp hM_closed.isCompact
  have hlow_inter_cl : ∀ t : unitInterval,
      (lowW t).val ∈ SineCurves.closedSineCurve → t = 0 ∨ t = 1 := by
    intro t ht
    rw [hlow_val t] at ht
    have hmem := range_warsawLowerArcParam ▸ mem_range_self t
    rcases ht with hgr | ⟨h0, hy1, _⟩
    · obtain ⟨⟨hx0, _⟩, hy⟩ := SineCurves.of_mem_graph hgr
      rcases hmem with (⟨h0', _⟩ | ⟨_, hm2⟩) | ⟨h1, _⟩
      · have : (warsawLowerArcParam t).1 = 0 := h0'; linarith
      · have : (warsawLowerArcParam t).2 = -2 := hm2; rw [hy] at this
        linarith [Real.neg_one_le_sin (warsawLowerArcParam t).1⁻¹]
      · right
        apply warsawLowerArcParam_injective
        rw [hlow1]
        have h1' : (warsawLowerArcParam t).1 = 1 := h1
        exact Prod.ext h1' (by rw [hy, h1', inv_one])
    · rcases hmem with (⟨_, _, hy2'⟩ | ⟨_, hm2⟩) | ⟨h1, _⟩
      · left
        apply warsawLowerArcParam_injective
        rw [hlow0]
        exact Prod.ext h0 (le_antisymm hy2' hy1)
      · have : (warsawLowerArcParam t).2 = -2 := hm2; linarith
      · have : (warsawLowerArcParam t).1 = 0 := h0; have : (warsawLowerArcParam t).1 = 1 := h1
        linarith
  have hlow_inj : Function.Injective lowW := fun s t hEq ↦
    warsawLowerArcParam_injective ((hlow_val s).symm.trans ((congrArg Subtype.val hEq).trans
      (hlow_val t)))
  let M₁ : Set M := {z | z.val.val ∈ SineCurves.closedSineCurve ∨ z.val ∈ lowW '' Icc 0 t₁}
  let M₂ : Set M := {z | z.val ∈ lowW '' Icc t₂ 1}
  have hM₁c : IsClosed M₁ :=
    ((SineCurves.isClosed_closedSineCurve.preimage continuous_subtype_val).union
      (isCompact_Icc.image lowW.continuous).isClosed).preimage continuous_subtype_val
  have hM₂c : IsClosed M₂ :=
    (isCompact_Icc.image lowW.continuous).isClosed.preimage continuous_subtype_val
  have hMcov : M₁ ∪ M₂ = univ := eq_univ_of_forall fun z ↦ z.property
  let p₁ : M := ⟨lowW 1, Or.inr ⟨1, ⟨le_top, le_rfl⟩, rfl⟩⟩
  have hp₁M₁ : p₁ ∈ M₁ := Or.inl (by
    change (lowW 1).val ∈ SineCurves.closedSineCurve
    rw [hlow_val 1, hlow1]
    exact Or.inl (by simpa using SineCurves.mk_mem_graph ⟨zero_lt_one, le_rfl⟩))
  have hp₁M₂ : p₁ ∈ M₂ := ⟨1, ⟨le_top, le_rfl⟩, rfl⟩
  have hMinter : M₁ ∩ M₂ = {p₁} := by
    ext z; simp only [M₁, M₂, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hz1, s, ⟨hs2, _⟩, hsEq⟩
      rcases hz1 with hcl | ⟨u, ⟨_, hu1⟩, huEq⟩
      · rcases hlow_inter_cl s (by rw [hsEq]; exact hcl) with rfl | rfl
        · have : (t₂ : ℝ) ≤ 0 := hs2; linarith
        · exact Subtype.ext hsEq.symm
      · have hsu : s = u := hlow_inj (hsEq.trans huEq.symm)
        have h21 : t₂ ≤ t₁ := (hsu ▸ hs2).trans hu1
        have : (t₂ : ℝ) ≤ t₁ := h21
        linarith
    · rintro rfl; exact ⟨hp₁M₁, hp₁M₂⟩
  have hM₁F : FixedPointProperty M₁ := by
    have _ : CompactSpace M₁ := isCompact_iff_compactSpace.mp hM₁c.isCompact
    let A : Set M₁ := {z | z.val.val.val ∈ SineCurves.closedSineCurve}
    let B : Set M₁ := {z | z.val.val ∈ lowW '' Icc 0 t₁}
    have hAc : IsClosed A :=
      SineCurves.isClosed_closedSineCurve.preimage
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
    have hBc : IsClosed B :=
      (isCompact_Icc.image lowW.continuous).isClosed.preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    have hcov : A ∪ B = univ := eq_univ_of_forall fun z ↦ z.property
    let q₀ : M₁ := ⟨⟨lowW 0, Or.inl (Or.inr ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩)⟩,
      Or.inr ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
    have hq₀A : q₀ ∈ A := by
      change (lowW 0).val ∈ SineCurves.closedSineCurve
      rw [hlow_val 0, hlow0]; exact Or.inr ⟨rfl, le_rfl, by norm_num⟩
    have hq₀B : q₀ ∈ B := ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩
    have hinter : A ∩ B = {q₀} := by
      ext z; simp only [A, B, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hcl, s, ⟨_, hs1⟩, hsEq⟩
        rcases hlow_inter_cl s (by rw [hsEq]; exact hcl) with rfl | rfl
        · exact Subtype.ext (Subtype.ext hsEq.symm)
        · have : (1 : ℝ) ≤ t₁ := hs1; linarith
      · rintro rfl; exact ⟨hq₀A, hq₀B⟩
    have hAF : FixedPointProperty A := by
      let eA : ClosedTopologistsSineCurve ≃ₜ A :=
        { toFun := fun p ↦ ⟨⟨⟨⟨p.val, Or.inl p.property⟩, Or.inl (Or.inl p.property)⟩,
            Or.inl p.property⟩, p.property⟩
          invFun := fun z ↦ ⟨z.val.val.val.val, z.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun :=
            (((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _).subtype_mk _
          continuous_invFun :=
            (continuous_subtype_val.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _ }
      exact (Homeomorph.fixedPointProperty_iff eA).1 closedSineCurve_fixedPointProperty
    have hBF : FixedPointProperty B := by
      let eB : (lowW '' Icc 0 t₁ : Set WarsawCircle) ≃ₜ B :=
        { toFun := fun z ↦ ⟨⟨⟨z.val, Or.inl (Or.inr z.property)⟩, Or.inr z.property⟩, z.property⟩
          invFun := fun z ↦ ⟨z.val.val.val, z.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun :=
            ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _
          continuous_invFun :=
            (continuous_subtype_val.comp (continuous_subtype_val.comp
              continuous_subtype_val)).subtype_mk _ }
      exact (Homeomorph.fixedPointProperty_iff eB).1
        (fixedPointProperty_image_Icc_of_injective lowW hlow_inj ht₁0)
    exact fixedPointProperty_of_union_isClosed_inter_singleton hAc hBc hcov hq₀A hq₀B hinter
      hAF hBF
  have hM₂F : FixedPointProperty M₂ := by
    let e₂ : (lowW '' Icc t₂ 1 : Set WarsawCircle) ≃ₜ M₂ :=
      { toFun := fun z ↦ ⟨⟨z.val, Or.inr z.property⟩, z.property⟩
        invFun := fun z ↦ ⟨z.val.val, z.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact (Homeomorph.fixedPointProperty_iff e₂).1
      (fixedPointProperty_image_Icc_of_injective lowW hlow_inj ht₂1)
  have hMF : FixedPointProperty M :=
    fixedPointProperty_of_union_isClosed_inter_singleton hM₁c hM₂c hMcov hp₁M₁ hp₁M₂ hMinter
      hM₁F hM₂F
  let fM : M → M := fun z ↦ ⟨f z.val, hrange_sub (mem_range_self z.val)⟩
  obtain ⟨z, hz⟩ := hMF.out fM ((f.continuous.comp continuous_subtype_val).subtype_mk _)
  exact ⟨z.val, congrArg Subtype.val hz⟩

/-- Every non-surjective continuous self-map of the Warsaw circle has a fixed point: its image lies
inside a closed subspace obtained from the closed topologist's sine curve by attaching one or two
intervals at single points. -/
private theorem warsawCircle_non_surj_fixedPoint (f : C(WarsawCircle, WarsawCircle))
    (hnsurj : ¬Function.Surjective f) : ∃ p : WarsawCircle, f p = p := by
  have hopen_compl : IsOpen (range f)ᶜ :=
    (isCompact_range f.continuous).isClosed.isOpen_compl
  have hne_compl : (range f)ᶜ.Nonempty := by
    by_contra hemp
    apply hnsurj
    intro y
    by_contra hnot
    exact hemp ⟨y, hnot⟩
  by_cases hgr_miss : ∃ p ∈ (range f)ᶜ, 0 < p.val.1 ∧ p.val.1 < 1 ∧ -3 / 2 < p.val.2
  · obtain ⟨w₀, hw₀, hw₀0, hw₀1, hw₀y⟩ := hgr_miss
    have hw₀gr := warsawCircle_box_mem_graph hw₀0 hw₀1 hw₀y
    have hcurve_cont : ContinuousOn (fun x : ℝ ↦ (x, Real.sin x⁻¹)) (Ioo 0 1) :=
      SineCurves.continuousOn_graphMap.mono fun _ hx ↦ hx.1
    have hpre_nhds : {x : ℝ | ∃ h : (x, Real.sin x⁻¹) ∈ SineCurves.warsawCircle,
        (⟨(x, Real.sin x⁻¹), h⟩ : WarsawCircle) ∈ (range f)ᶜ} ∈ 𝓝 w₀.val.1 := by
      obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.1 hopen_compl
      have hw₀V : w₀.val ∈ V := by
        have : w₀ ∈ Subtype.val ⁻¹' V := hVeq.symm ▸ hw₀
        exact this
      have hopenI : IsOpen (Ioo 0 1 ∩ (fun x : ℝ ↦ (x, Real.sin x⁻¹)) ⁻¹' V) :=
        hcurve_cont.isOpen_inter_preimage isOpen_Ioo hVo
      refine Filter.mem_of_superset (hopenI.mem_nhds ⟨⟨hw₀0, hw₀1⟩, ?_⟩) ?_
      · have hy := (SineCurves.of_mem_graph hw₀gr).2
        change (w₀.val.1, Real.sin w₀.val.1⁻¹) ∈ V
        rwa [← hy]
      · rintro x ⟨⟨hx0, hx1⟩, hxV⟩
        refine ⟨Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨hx0, hx1.le⟩)), ?_⟩
        rw [← hVeq]
        exact hxV
    obtain ⟨r, hrpos, hrball⟩ := Metric.mem_nhds_iff.1 hpre_nhds
    let δ : ℝ := min (r / 2) (min (w₀.val.1 / 2) ((1 - w₀.val.1) / 2))
    have hδpos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    let b : ℝ := w₀.val.1 - δ
    let c : ℝ := w₀.val.1 + δ
    have hδb : δ ≤ w₀.val.1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδc : δ ≤ (1 - w₀.val.1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hb0 : 0 < b := by dsimp [b]; linarith
    have hbc : b < c := by dsimp [b, c]; linarith
    have hc1 : c < 1 := by dsimp [c]; linarith
    refine warsawCircle_fixedPoint_of_miss_graph_interval f hb0 hbc hc1 fun p ⟨h1, h2, h3⟩ ↦ ?_
    have hdist : (f p).val.1 ∈ Metric.ball w₀.val.1 r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδr : δ ≤ r / 2 := min_le_left _ _
      constructor <;> linarith
    obtain ⟨hmem, hnotr⟩ := hrball hdist
    have hgr := warsawCircle_box_mem_graph (hb0.trans h1) (h2.trans hc1) h3
    have hEq : (⟨((f p).val.1, Real.sin (f p).val.1⁻¹), hmem⟩ : WarsawCircle) = f p :=
      Subtype.ext (Prod.ext rfl (SineCurves.of_mem_graph hgr).2.symm)
    exact hnotr (by rw [hEq]; exact mem_range_self p)
  · push Not at hgr_miss
    obtain ⟨w₀, hw₀⟩ := hne_compl
    have hw₀_not_cl : w₀.val ∉ SineCurves.closedSineCurve := by
      intro hcl
      have hw₀_in_cl_graph : w₀.val ∈ closure SineCurves.graph :=
        SineCurves.closure_graph.symm ▸ hcl
      obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.1 hopen_compl
      have hw₀V : w₀.val ∈ V := by
        have : w₀ ∈ Subtype.val ⁻¹' V := hVeq.symm ▸ hw₀
        exact this
      obtain ⟨q, hqV, hqgr⟩ := mem_closure_iff.1 hw₀_in_cl_graph V hVo hw₀V
      obtain ⟨⟨hq0, hq1⟩, hqy⟩ := SineCurves.of_mem_graph hqgr
      by_cases hq1' : q.1 < 1
      · let qW : WarsawCircle := ⟨q, Or.inl (Or.inl hqgr)⟩
        have hq_compl : qW ∈ (range f)ᶜ := by rw [← hVeq]; exact hqV
        have hle := hgr_miss qW hq_compl hq0 hq1'
        change q.2 ≤ -3 / 2 at hle
        rw [hqy] at hle
        linarith [Real.neg_one_le_sin q.1⁻¹]
      · have hqeq : q.1 = 1 := le_antisymm hq1 (le_of_not_gt hq1')
        obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.1 hVo q hqV
        have hcont : ContinuousAt (fun x : ℝ ↦ (x, Real.sin x⁻¹)) 1 :=
          continuousAt_id.prodMk (Real.continuous_sin.continuousAt.comp
            (continuousAt_inv₀ one_ne_zero))
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1 hcont r hrpos
        let x : ℝ := 1 - min (δ / 2) (1 / 2)
        have hx0 : 0 < x := by have := min_le_right (δ / 2) (1 / 2); dsimp [x]; linarith
        have hx1 : x < 1 := by
          have : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num); dsimp [x]; linarith
        have hxV : (x, Real.sin x⁻¹) ∈ V := by
          apply hrball
          have hqeq' : q = (1, Real.sin (1 : ℝ)⁻¹) := Prod.ext hqeq (by rw [hqy, hqeq])
          rw [hqeq']
          apply hδ
          rw [Real.dist_eq, abs_lt]
          have := min_le_left (δ / 2) (1 / 2)
          constructor <;> [linarith; linarith]
        let qW : WarsawCircle :=
          ⟨(x, Real.sin x⁻¹), Or.inl (Or.inl (SineCurves.mk_mem_graph ⟨hx0, hx1.le⟩))⟩
        have hq_compl : qW ∈ (range f)ᶜ := by rw [← hVeq]; exact hxV
        have hle := hgr_miss qW hq_compl hx0 hx1
        change Real.sin x⁻¹ ≤ -3 / 2 at hle
        linarith [Real.neg_one_le_sin x⁻¹]
    have hw₀_low : w₀.val ∈ range warsawLowerArcParam := by
      rw [range_warsawLowerArcParam]
      rcases w₀.property with hcl | ((⟨h0, hy1, hy2⟩ | hbot) | hright)
      · exact (hw₀_not_cl hcl).elim
      · by_cases hy : -1 ≤ w₀.val.2
        · exact (hw₀_not_cl (Or.inr ⟨h0, hy, hy2⟩)).elim
        · exact Or.inl (Or.inl ⟨h0, hy1, le_of_not_ge hy⟩)
      · exact Or.inl (Or.inr hbot)
      · exact Or.inr hright
    obtain ⟨t₀, ht₀⟩ := hw₀_low
    have hlow0 : warsawLowerArcParam 0 = (0, -1) := by
      change (if (0 : ℝ) ≤ 1 / 3 then ((0 : ℝ), -1 - 3 * 0) else _) = _; norm_num
    have hlow1 : warsawLowerArcParam 1 = (1, Real.sin 1) := by
      change (if (1 : ℝ) ≤ 1 / 3 then _ else if (1 : ℝ) ≤ 2 / 3 then _ else _) = _; norm_num
    have ht₀_ne0 : t₀ ≠ 0 := fun h ↦
      hw₀_not_cl (Or.inr (by rw [← ht₀, h, hlow0]; exact ⟨rfl, le_rfl, by norm_num⟩))
    have ht₀_ne1 : t₀ ≠ 1 := fun h ↦
      hw₀_not_cl (Or.inl (by
        rw [← ht₀, h, hlow1]; simpa using SineCurves.mk_mem_graph ⟨zero_lt_one, le_rfl⟩))
    have ht₀0 : 0 < (t₀ : ℝ) := lt_of_le_of_ne t₀.property.1 (fun h ↦ ht₀_ne0 (Subtype.ext h.symm))
    have ht₀1 : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.property.2 (fun h ↦ ht₀_ne1 (Subtype.ext h))
    have hmemW : ∀ t : unitInterval, warsawLowerArcParam t ∈ SineCurves.warsawCircle := fun t ↦ by
      rcases (range_warsawLowerArcParam ▸ mem_range_self t) with (⟨h0, hy1, hy2⟩ | hbot) | hright
      · exact Or.inr (Or.inl (Or.inl ⟨h0, hy1, by linarith⟩))
      · exact Or.inr (Or.inl (Or.inr hbot))
      · exact Or.inr (Or.inr hright)
    let lowW : C(unitInterval, WarsawCircle) :=
      ⟨fun t ↦ ⟨warsawLowerArcParam t, hmemW t⟩, warsawLowerArcParam.continuous.subtype_mk hmemW⟩
    have hpre_nhds : lowW ⁻¹' (range f)ᶜ ∈ 𝓝 t₀ :=
      (hopen_compl.preimage lowW.continuous).mem_nhds (by
        change lowW t₀ ∈ (range f)ᶜ
        have : lowW t₀ = w₀ := Subtype.ext ht₀
        rwa [this])
    obtain ⟨r, hrpos, hrball⟩ := Metric.mem_nhds_iff.1 hpre_nhds
    let δ : ℝ := min (r / 2) (min ((t₀ : ℝ) / 2) ((1 - (t₀ : ℝ)) / 2))
    have hδpos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hδ1 : δ ≤ (t₀ : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ (1 - (t₀ : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    let t₁ : unitInterval := ⟨(t₀ : ℝ) - δ, by linarith,
      by have : (t₀ : ℝ) ≤ 1 := t₀.property.2; linarith⟩
    let t₂ : unitInterval := ⟨(t₀ : ℝ) + δ,
      by have : (0 : ℝ) ≤ t₀ := t₀.property.1; linarith, by linarith⟩
    have ht₁0 : (0 : ℝ) < t₁ := by dsimp [t₁]; linarith
    have ht₁t₂ : (t₁ : ℝ) < t₂ := by dsimp [t₁, t₂]; linarith
    have ht₂1 : (t₂ : ℝ) < 1 := by dsimp [t₂]; linarith
    refine warsawCircle_fixedPoint_of_miss_lower_arc f lowW (fun _ ↦ rfl) ht₁0 ht₁t₂ ht₂1
      fun p s hsEq ↦ ?_
    by_cases h1 : s ≤ t₁
    · exact Or.inl h1
    · by_cases h2 : t₂ ≤ s
      · exact Or.inr h2
      · exfalso
        have hdist : s ∈ Metric.ball t₀ r := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
          have hδr : δ ≤ r / 2 := min_le_left _ _
          have h1' : (t₁ : ℝ) < (s : ℝ) := lt_of_not_ge h1
          have h2' : (s : ℝ) < (t₂ : ℝ) := lt_of_not_ge h2
          constructor <;> [linarith; linarith]
        exact hrball hdist (hsEq ▸ mem_range_self p)

/-- The Warsaw circle has the fixed-point property: surjective continuous self-maps preserve the
limit segment (yielding a fixed point there by the intermediate value theorem), while
non-surjective self-maps factor through a closed union of a scaled closed topologist's sine curve
and intervals glued at single points. -/
theorem warsawCircle_fixedPointProperty : FixedPointProperty WarsawCircle := by
  refine ⟨fun f hf ↦ ?_⟩
  by_cases hsurj : Function.Surjective f
  · exact warsawCircle_surj_fixedPoint ⟨f, hf⟩ hsurj
  · exact warsawCircle_non_surj_fixedPoint ⟨f, hf⟩ hsurj

/-! ### 5F. Wazewski's universal dendrite -/

/-- Wazewski's universal dendrite has a countable dispersion set, namely its countable set of
retained branch ports. -/
theorem universalDendrite_hasCountableDispersionSet :
    HasCountableDispersionSet UniversalDendriteConstruction.Space := by
  let _ : MetricSpace UniversalDendriteConstruction.Space :=
    TopologicalSpace.metrizableSpaceMetric UniversalDendriteConstruction.Space
  have _ : LocallyPathConnectedSpace UniversalDendriteConstruction.Space :=
    LocallyConnectedPaths.locallyPathConnectedSpace
  have _ : ArcConnectedSpace UniversalDendriteConstruction.Space :=
    UniversalDendriteConstruction.arcConnectedSpace
  refine ⟨UniversalDendriteConstruction.retainedPorts,
    UniversalDendriteConstruction.countable_retainedPorts, ?_⟩
  intro S hSsub hSconn a ha b hb
  by_contra hab
  obtain ⟨p, hp⟩ := ArcConnectedSpace.exists_injective_path a b hab
  have hpsub : range p ⊆ S :=
    UniversalDendriteConstruction.dendriteSpace.2.2.2.2.arc_subset_of_isPreconnected
      hSconn ha hb p hp
  have hpcmp : IsCompact (range p) := isCompact_range p.continuous
  have hpconn : IsPreconnected (range p) := isPreconnected_range p.continuous
  have hpnonsub : ¬(range p).Subsingleton := fun hsub ↦
    hab (hsub ⟨0, p.source⟩ ⟨1, p.target⟩)
  obtain ⟨c, hc_range, hc_port⟩ :=
    UniversalDendriteConstruction.retainedPorts_meets_subcontinuum hpcmp hpconn hpnonsub
  exact hSsub (hpsub hc_range) hc_port

/-- Wazewski's universal dendrite has covering dimension at most `1`. -/
theorem universalDendrite_dimAtMostOne :
    DimAtMostOneSpace UniversalDendriteConstruction.Space := by
  have _ : HasCountableDispersionSet UniversalDendriteConstruction.Space :=
    universalDendrite_hasCountableDispersionSet
  exact sigmaCompact_regular_t1_hasCountableDispersionSet_dimAtMostOne

/-- Attaching a unit interval at a point `p` of a T₂ space is homeomorphic to the wedge sum
`WedgeAt X unitInterval p 0`. -/
private def arcAttachment_homeomorph_wedgeAt {X : Type*} [TopologicalSpace X] [T2Space X]
    (p : X) : DendriteTheory.ArcAttachment.Space p ≃ₜ WedgeAt X unitInterval p 0 := by
  classical
  let toW : DendriteTheory.ArcAttachment.Space p → WedgeAt X unitInterval p 0 := fun z ↦
    if z.val.2 = 0 then WedgeAt.inl z.val.1 else WedgeAt.inr z.val.2
  let fromW : WedgeAt X unitInterval p 0 → DendriteTheory.ArcAttachment.Space p :=
    WedgeAt.paste (DendriteTheory.ArcAttachment.base p) (DendriteTheory.ArcAttachment.arm p)
  have hto_cont : Continuous toW := by
    rw [continuous_iff_isClosed]
    intro C hCc
    let F₁ : Set (DendriteTheory.ArcAttachment.Space p) := {z | z.val.2 = 0}
    let F₂ : Set (DendriteTheory.ArcAttachment.Space p) := {z | z.val.1 = p}
    have hF₁c : IsClosed F₁ :=
      isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    have hF₂c : IsClosed F₂ :=
      isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
    let f₁ : DendriteTheory.ArcAttachment.Space p → WedgeAt X unitInterval p 0 :=
      fun z ↦ WedgeAt.inl z.val.1
    let f₂ : DendriteTheory.ArcAttachment.Space p → WedgeAt X unitInterval p 0 :=
      fun z ↦ WedgeAt.inr z.val.2
    have hf₁c : Continuous f₁ :=
      WedgeAt.continuous_inl.comp (continuous_fst.comp continuous_subtype_val)
    have hf₂c : Continuous f₂ :=
      WedgeAt.continuous_inr.comp (continuous_snd.comp continuous_subtype_val)
    have hagree : ∀ z ∈ F₁ ∩ F₂, f₁ z = f₂ z := by
      rintro z ⟨h2, h1⟩
      change WedgeAt.inl z.val.1 = WedgeAt.inr z.val.2
      rw [h1, h2, WedgeAt.inl_base, WedgeAt.inr_base]
    have hpre : toW ⁻¹' C = (F₁ ∩ f₁ ⁻¹' C) ∪ (F₂ ∩ f₂ ⁻¹' C) := by
      ext z
      simp only [mem_preimage, mem_union, mem_inter_iff, toW]
      by_cases h2 : z.val.2 = 0
      · have hF₁ : z ∈ F₁ := h2
        simp only [h2, ↓reduceIte, hF₁, true_and]
        exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨hF₂, h⟩ ↦ by
          change f₁ z ∈ C; rwa [hagree z ⟨hF₁, hF₂⟩]⟩
      · have hF₁ : z ∉ F₁ := h2
        have hF₂ : z ∈ F₂ := z.property.resolve_left h2
        simp only [h2, ↓reduceIte, hF₁, false_and, false_or, hF₂, true_and]
        rfl
    rw [hpre]
    exact (hF₁c.inter (hCc.preimage hf₁c)).union (hF₂c.inter (hCc.preimage hf₂c))
  have hfrom_cont : Continuous fromW :=
    WedgeAt.continuous_paste (DendriteTheory.ArcAttachment.base p).continuous
      (DendriteTheory.ArcAttachment.arm p).continuous (DendriteTheory.ArcAttachment.arm_zero p).symm
  refine ⟨⟨toW, fromW, fun z ↦ ?_, fun w ↦ ?_⟩, hto_cont, hfrom_cont⟩
  · by_cases h2 : z.val.2 = 0
    · have hto : toW z = WedgeAt.inl z.val.1 := by simp only [toW, h2, ↓reduceIte]
      rw [hto]
      change WedgeAt.paste _ _ (WedgeAt.inl z.val.1) = z
      rw [WedgeAt.paste_inl]
      exact Subtype.ext (Prod.ext rfl h2.symm)
    · have h1 : z.val.1 = p := z.property.resolve_left h2
      have hto : toW z = WedgeAt.inr z.val.2 := by simp only [toW, h2, ↓reduceIte]
      rw [hto]
      change WedgeAt.paste _ _ (WedgeAt.inr z.val.2) = z
      rw [WedgeAt.paste_inr _ _ (DendriteTheory.ArcAttachment.arm_zero p).symm]
      exact Subtype.ext (Prod.ext h1.symm rfl)
  · cases w with
    | glue =>
      have hfrom : fromW WedgeAt.glue = DendriteTheory.ArcAttachment.base p p := rfl
      rw [hfrom]
      have h2 : (DendriteTheory.ArcAttachment.base p p).val.2 = 0 := rfl
      simp only [toW, h2, ↓reduceIte]
      exact WedgeAt.inl_base
    | left x =>
      have hfrom : fromW (WedgeAt.left x) = DendriteTheory.ArcAttachment.base p x.val := rfl
      rw [hfrom]
      have h2 : (DendriteTheory.ArcAttachment.base p x.val).val.2 = 0 := rfl
      simp only [toW, h2, ↓reduceIte]
      exact WedgeAt.inl_of_ne x.property
    | right t =>
      have hfrom : fromW (WedgeAt.right t) = DendriteTheory.ArcAttachment.arm p t.val := rfl
      rw [hfrom]
      have h2 : (DendriteTheory.ArcAttachment.arm p t.val).val.2 ≠ 0 := t.property
      simp only [toW, h2, ↓reduceIte]
      exact WedgeAt.inr_of_ne t.property

/-- Every finite attachment stage of Wazewski's universal dendrite has the fixed-point property. -/
private theorem universalDendrite_stage_fixedPointProperty (n : ℕ) :
    FixedPointProperty (UniversalDendriteConstruction.stage n).carrier := by
  induction n with
  | zero => exact unitInterval_fixedPointProperty
  | succ n ih =>
    have _ : FixedPointProperty (UniversalDendriteConstruction.stage n).carrier := ih
    have _ : FixedPointProperty unitInterval := unitInterval_fixedPointProperty
    have hW : FixedPointProperty (WedgeAt (UniversalDendriteConstruction.stage n).carrier
        unitInterval (UniversalDendriteConstruction.attachmentPoint n) 0) :=
      wedgeAt_fixedPointProperty_iff.2 ⟨ih, unitInterval_fixedPointProperty⟩
    exact (Homeomorph.fixedPointProperty_iff
      (arcAttachment_homeomorph_wedgeAt (UniversalDendriteConstruction.attachmentPoint n))).2 hW

/-- Wazewski's universal dendrite has the fixed-point property (via the finite-stage retractions
and compactness of the sequential inverse limit). -/
theorem universalDendrite_fixedPointProperty :
    FixedPointProperty UniversalDendriteConstruction.Space := by
  let _ : MetricSpace UniversalDendriteConstruction.Space :=
    TopologicalSpace.metrizableSpaceMetric UniversalDendriteConstruction.Space
  refine ⟨fun f hf ↦ ?_⟩
  let proj (n : ℕ) := SequentialInverseLimit.projection
    (X := fun k ↦ (UniversalDendriteConstruction.stage k).carrier)
    UniversalDendriteConstruction.bonding n
  have hfix_stage : ∀ n : ℕ, ∃ x : (UniversalDendriteConstruction.stage n).carrier,
      proj n (f (UniversalDendriteConstruction.retained n x)) = x := fun n ↦
    (universalDendrite_stage_fixedPointProperty n).out
      (fun x ↦ proj n (f (UniversalDendriteConstruction.retained n x)))
      ((proj n).continuous.comp (hf.comp (UniversalDendriteConstruction.retained n).continuous))
  let x : ∀ n, (UniversalDendriteConstruction.stage n).carrier := fun n ↦ (hfix_stage n).choose
  have hx : ∀ n, proj n (f (UniversalDendriteConstruction.retained n (x n))) = x n :=
    fun n ↦ (hfix_stage n).choose_spec
  let z : ℕ → UniversalDendriteConstruction.Space :=
    fun n ↦ UniversalDendriteConstruction.retained n (x n)
  obtain ⟨w, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := z) (fun _ ↦ trivial)
  refine ⟨w, Subtype.ext (funext fun m ↦ ?_)⟩
  have hlim_lhs : Tendsto (fun k ↦ proj m (f (z (φ k)))) atTop (𝓝 (proj m (f w))) :=
    ((proj m).continuous.comp hf).continuousAt.tendsto.comp hφ_lim
  have hlim_rhs : Tendsto (fun k ↦ proj m (z (φ k))) atTop (𝓝 (proj m w)) :=
    (proj m).continuous.continuousAt.tendsto.comp hφ_lim
  have hev : ∀ᶠ k in atTop, proj m (f (z (φ k))) = proj m (z (φ k)) := by
    refine Filter.eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩
    have hmk : m ≤ φ k := hk.trans (hφ_mono.id_le k)
    have hself : proj (φ k) (z (φ k)) = x (φ k) :=
      SequentialInverseLimit.projection_retainedStage_self
        (X := fun n ↦ (UniversalDendriteConstruction.stage n).carrier)
        UniversalDendriteConstruction.bonding UniversalDendriteConstruction.inclusion
        UniversalDendriteConstruction.bonding_inclusion (φ k) (x (φ k))
    have hEq : proj (φ k) (f (z (φ k))) = proj (φ k) (z (φ k)) := by
      rw [hself]; exact hx (φ k)
    exact SequentialInverseLimit.projection_eq_of_le
      (X := fun n ↦ (UniversalDendriteConstruction.stage n).carrier)
      UniversalDendriteConstruction.bonding hmk hEq
  exact tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs

/-- Stage-wise contraction homotopy on stage `n` of Wazewski's universal dendrite, bundled with
its waiting property up to time `1 / 2^(n + 1)` so recursion is purely structural. -/
private def universalDendriteStageHomotopyAux :
    ∀ n : ℕ, { H : C(unitInterval × (UniversalDendriteConstruction.stage n).carrier,
      (UniversalDendriteConstruction.stage n).carrier) //
      ∀ (t : unitInterval) (x : (UniversalDendriteConstruction.stage n).carrier),
        (t : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ → H (t, x) = x }
  | 0 =>
    ⟨{ toFun := fun p ↦
        let x : unitInterval := p.2
        ⟨min 1 (2 - 2 * (p.1 : ℝ)) * (x : ℝ), by
          have ht0 : (0 : ℝ) ≤ p.1 := p.1.property.1
          have ht1 : (p.1 : ℝ) ≤ 1 := p.1.property.2
          have hx0 : (0 : ℝ) ≤ x := x.property.1
          have hx1 : (x : ℝ) ≤ 1 := x.property.2
          have hc0 : 0 ≤ min 1 (2 - 2 * (p.1 : ℝ)) := le_min zero_le_one (by linarith)
          have hc1 : min 1 (2 - 2 * (p.1 : ℝ)) ≤ 1 := min_le_left _ _
          exact ⟨mul_nonneg hc0 hx0, by nlinarith⟩⟩
       continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous fun p : unitInterval × unitInterval ↦ (p.2 : ℝ) :=
          continuous_subtype_val.comp continuous_snd
        exact (continuous_const.min (continuous_const.sub (continuous_const.mul h1))).mul h2 },
     fun t x ht ↦ by
      let x' : unitInterval := x
      apply Subtype.ext
      change min 1 (2 - 2 * (t : ℝ)) * (x' : ℝ) = (x' : ℝ)
      have h1 : (1 : ℝ) ≤ 2 - 2 * (t : ℝ) := by
        have : (t : ℝ) ≤ 1 / 2 := by simpa using ht
        linarith
      rw [min_eq_left h1, one_mul]⟩
  | n + 1 =>
    let IH := universalDendriteStageHomotopyAux n
    let Hn := IH.val
    let hwait := IH.property
    let scale : unitInterval → ℝ := fun t ↦ max 0 (min 1 (2 - (2 : ℝ) ^ (n + 2) * (t : ℝ)))
    have hscale_mem : ∀ t : unitInterval, scale t ∈ Icc (0 : ℝ) 1 := fun t ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hscale_cont : Continuous scale := by
      dsimp only [scale]
      exact continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
    ⟨{ toFun := fun p ↦
        ⟨(Hn (p.1, p.2.val.1),
          ⟨scale p.1 * (p.2.val.2 : ℝ),
            mul_nonneg (hscale_mem p.1).1 p.2.val.2.property.1,
            by nlinarith [(hscale_mem p.1).1, (hscale_mem p.1).2,
              p.2.val.2.property.1, p.2.val.2.property.2]⟩), by
          rcases p.2.property with h2 | h1
          · left
            apply Subtype.ext
            have h0 : (p.2.val.2 : ℝ) = 0 := congrArg Subtype.val h2
            change scale p.1 * (p.2.val.2 : ℝ) = 0
            rw [h0, mul_zero]
          · by_cases ht : (p.1 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹
            · right
              change Hn (p.1, p.2.val.1) = UniversalDendriteConstruction.attachmentPoint n
              rw [h1]
              exact hwait p.1 (UniversalDendriteConstruction.attachmentPoint n) ht
            · left
              apply Subtype.ext
              change scale p.1 * (p.2.val.2 : ℝ) = 0
              have hgt : ((2 : ℝ) ^ (n + 1))⁻¹ < (p.1 : ℝ) := lt_of_not_ge ht
              have hmul : 2 ≤ (2 : ℝ) ^ (n + 2) * (p.1 : ℝ) := by
                have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
                have h1' : 1 < (2 : ℝ) ^ (n + 1) * (p.1 : ℝ) := by
                  calc (1 : ℝ) = (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (n + 1))⁻¹ :=
                        (mul_inv_cancel₀ hpos.ne').symm
                    _ < (2 : ℝ) ^ (n + 1) * (p.1 : ℝ) := mul_lt_mul_of_pos_left hgt hpos
                rw [pow_succ]
                linarith
              have hs0 : scale p.1 = 0 := by
                dsimp only [scale]
                have hle0 : 2 - (2 : ℝ) ^ (n + 2) * (p.1 : ℝ) ≤ 0 := by linarith
                rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
              rw [hs0, zero_mul]⟩
       continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (Hn.continuous.comp (continuous_fst.prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk ?_
        refine Continuous.subtype_mk ?_ _
        exact (hscale_cont.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_snd.comp
            (continuous_subtype_val.comp continuous_snd))) },
     fun t z ht ↦ by
      apply Subtype.ext
      apply Prod.ext
      · have ht' : (t : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by
          have hle : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 2) := by
            rw [pow_succ (2 : ℝ) (n + 1)]
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]
          exact ht.trans (inv_anti₀ (by positivity) hle)
        exact hwait t z.val.1 ht'
      · apply Subtype.ext
        change max 0 (min 1 (2 - (2 : ℝ) ^ (n + 2) * (t : ℝ))) * (z.val.2 : ℝ) = (z.val.2 : ℝ)
        have hmul : (2 : ℝ) ^ (n + 2) * (t : ℝ) ≤ 1 := by
          calc (2 : ℝ) ^ (n + 2) * (t : ℝ)
              ≤ (2 : ℝ) ^ (n + 2) * ((2 : ℝ) ^ (n + 2))⁻¹ :=
                mul_le_mul_of_nonneg_left ht (by positivity)
            _ = 1 := mul_inv_cancel₀ (by positivity)
        have hmin : min 1 (2 - (2 : ℝ) ^ (n + 2) * (t : ℝ)) = 1 := min_eq_left (by linarith)
        rw [hmin, max_eq_right zero_le_one, one_mul]⟩

/-- Stage-wise contraction homotopy on stage `n` of Wazewski's universal dendrite. -/
private def universalDendriteStageHomotopy (n : ℕ) :
    C(unitInterval × (UniversalDendriteConstruction.stage n).carrier,
      (UniversalDendriteConstruction.stage n).carrier) :=
  (universalDendriteStageHomotopyAux n).val

/-- Wazewski's universal dendrite is contractible. -/
theorem universalDendrite_contractible :
    ContractibleSpace UniversalDendriteConstruction.Space := by
  let proj (n : ℕ) := SequentialInverseLimit.projection
    (X := fun k ↦ (UniversalDendriteConstruction.stage k).carrier)
    UniversalDendriteConstruction.bonding n
  let coord (n : ℕ) : C(unitInterval × UniversalDendriteConstruction.Space,
      (UniversalDendriteConstruction.stage n).carrier) :=
    (universalDendriteStageHomotopy n).comp
      (ContinuousMap.id unitInterval |>.prodMap (proj n))
  have hbond : ∀ n p, UniversalDendriteConstruction.bonding n (coord (n + 1) p) = coord n p := by
    intro n p
    change universalDendriteStageHomotopy n (p.1,
      UniversalDendriteConstruction.bonding n (proj (n + 1) p.2)) =
      universalDendriteStageHomotopy n (p.1, proj n p.2)
    rw [SequentialInverseLimit.bonding_projection
      (X := fun k ↦ (UniversalDendriteConstruction.stage k).carrier)
      UniversalDendriteConstruction.bonding n p.2]
  let H : C(unitInterval × UniversalDendriteConstruction.Space,
      UniversalDendriteConstruction.Space) :=
    SequentialInverseLimit.lift
      (X := fun k ↦ (UniversalDendriteConstruction.stage k).carrier)
      UniversalDendriteConstruction.bonding coord hbond
  let base0 : (UniversalDendriteConstruction.stage 0).carrier := (0 : unitInterval)
  have hH0 : ∀ n (x : (UniversalDendriteConstruction.stage n).carrier),
      universalDendriteStageHomotopy n (0, x) = x := fun n x ↦
    (universalDendriteStageHomotopyAux n).property 0 x (by positivity)
  have hH1 : ∀ n (x : (UniversalDendriteConstruction.stage n).carrier),
      universalDendriteStageHomotopy n (1, x) =
        proj n (UniversalDendriteConstruction.retained 0 base0) := by
    intro n
    induction n with
    | zero =>
      intro x
      let x' : unitInterval := x
      have hself : proj 0 (UniversalDendriteConstruction.retained 0 base0) = base0 :=
        SequentialInverseLimit.projection_retainedStage_self
          (X := fun k ↦ (UniversalDendriteConstruction.stage k).carrier)
          UniversalDendriteConstruction.bonding UniversalDendriteConstruction.inclusion
          UniversalDendriteConstruction.bonding_inclusion 0 base0
      rw [hself]
      apply Subtype.ext
      change min 1 (2 - 2 * (1 : ℝ)) * (x' : ℝ) = 0
      norm_num
    | succ n ih =>
      intro z
      have hstep : proj (n + 1) (UniversalDendriteConstruction.retained 0 base0) =
          UniversalDendriteConstruction.inclusion n
            (proj n (UniversalDendriteConstruction.retained 0 base0)) := by
        have h1 : proj (n + 1) (UniversalDendriteConstruction.retained 0 base0) =
            SequentialInverseLimit.forward
              (X := fun k ↦ (UniversalDendriteConstruction.stage k).carrier)
              UniversalDendriteConstruction.inclusion 0 (n + 1) (Nat.zero_le _) base0 :=
          SequentialInverseLimit.projection_retainedStage
            (X := fun k ↦ (UniversalDendriteConstruction.stage k).carrier)
            UniversalDendriteConstruction.bonding UniversalDendriteConstruction.inclusion
            UniversalDendriteConstruction.bonding_inclusion 0 (n + 1) (Nat.zero_le _) base0
        have h2 : proj n (UniversalDendriteConstruction.retained 0 base0) =
            SequentialInverseLimit.forward
              (X := fun k ↦ (UniversalDendriteConstruction.stage k).carrier)
              UniversalDendriteConstruction.inclusion 0 n (Nat.zero_le _) base0 :=
          SequentialInverseLimit.projection_retainedStage
            (X := fun k ↦ (UniversalDendriteConstruction.stage k).carrier)
            UniversalDendriteConstruction.bonding UniversalDendriteConstruction.inclusion
            UniversalDendriteConstruction.bonding_inclusion 0 n (Nat.zero_le _) base0
        rw [h1, h2, SequentialInverseLimit.forward_succ]
        rfl
      rw [hstep]
      apply Subtype.ext
      apply Prod.ext
      · change universalDendriteStageHomotopy n (1, z.val.1) =
          proj n (UniversalDendriteConstruction.retained 0 base0)
        exact ih z.val.1
      · apply Subtype.ext
        change max 0 (min 1 (2 - (2 : ℝ) ^ (n + 2) * (1 : ℝ))) * (z.val.2 : ℝ) = 0
        have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith
        have hle0 : 2 - (2 : ℝ) ^ (n + 2) * (1 : ℝ) ≤ 0 := by linarith
        rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0, zero_mul]
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨UniversalDendriteConstruction.retained 0 base0, ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := fun z ↦ Subtype.ext (funext fun n ↦ hH0 n (proj n z))
    map_one_left := fun z ↦ Subtype.ext (funext fun n ↦ hH1 n (proj n z)) }⟩⟩

/-- A homeomorphism preserves the cardinality of the connected components of a punctured space. -/
private def punctureComponentsEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (p : X) :
    ConnectedComponents ({p}ᶜ : Set X) ≃ ConnectedComponents ({e p}ᶜ : Set Y) :=
  let e' : ({p}ᶜ : Set X) ≃ₜ ({e p}ᶜ : Set Y) :=
    { toFun := fun x ↦ ⟨e x.val, fun h ↦ x.property (e.injective h)⟩
      invFun := fun y ↦ ⟨e.symm y.val, fun h ↦ y.property (by
        have h' : e.symm y.val = p := h
        have := congrArg e h'
        rwa [e.apply_symm_apply] at this)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  { toFun := e'.continuous.connectedComponentsMap
    invFun := e'.symm.continuous.connectedComponentsMap
    left_inv := fun c ↦ by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
        e'.symm_apply_apply]
    right_inv := fun c ↦ by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
        e'.apply_symm_apply] }

/-- Wazewski's universal dendrite is not homogeneous: branch points have infinitely many
complementary components, while non-branch points have at most two. -/
theorem universalDendrite_not_homogeneous :
    ¬HomogeneousSpace UniversalDendriteConstruction.Space := by
  intro ⟨hhom⟩
  let p : UniversalDendriteConstruction.Space :=
    UniversalDendriteConstruction.retained 0 ((UniversalDendriteConstruction.stage 0).port 0)
  have hp : p ∈ UniversalDendriteConstruction.retainedPorts :=
    mem_iUnion.2 ⟨0, mem_range_self 0⟩
  have hnot_univ : ¬(univ : Set UniversalDendriteConstruction.Space).Countable := by
    intro huc
    have _ : Countable UniversalDendriteConstruction.Space := Set.countable_univ_iff.1 huc
    have _ : Countable unitInterval :=
      Function.Injective.countable (UniversalDendriteConstruction.injective_retained 0)
    have hIcc : (Icc (0 : ℝ) 1).Countable := by
      have heq : (Subtype.val '' (univ : Set unitInterval)) = Icc (0 : ℝ) 1 := by
        ext t
        simp [unitInterval]
      rw [← heq]
      exact (Set.to_countable (univ : Set unitInterval)).image Subtype.val
    have hle : Cardinal.mk (Icc (0 : ℝ) 1) ≤ Cardinal.aleph0 := hIcc.le_aleph0
    rw [Cardinal.mk_Icc_real (by norm_num : (0 : ℝ) < 1)] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  have hnonport : ∃ q : UniversalDendriteConstruction.Space,
      q ∉ UniversalDendriteConstruction.retainedPorts := by
    by_contra h
    push Not at h
    exact hnot_univ (UniversalDendriteConstruction.countable_retainedPorts.mono fun x _ ↦ h x)
  obtain ⟨q, hq⟩ := hnonport
  obtain ⟨h, hh⟩ := hhom p q
  have hinf : Infinite (ConnectedComponents ({p}ᶜ : Set UniversalDendriteConstruction.Space)) :=
    (UniversalDendriteConstruction.infinite_components_iff_retainedPort p).2 hp
  have hfin : Finite (ConnectedComponents ({q}ᶜ : Set UniversalDendriteConstruction.Space)) :=
    (UniversalDendriteConstruction.nonport_atMostTwo hq).finite
  have heq : ConnectedComponents ({p}ᶜ : Set UniversalDendriteConstruction.Space) ≃
      ConnectedComponents ({q}ᶜ : Set UniversalDendriteConstruction.Space) :=
    hh ▸ punctureComponentsEquiv h p
  have _ : Infinite (ConnectedComponents ({q}ᶜ : Set UniversalDendriteConstruction.Space)) :=
    (Equiv.infinite_iff heq).1 hinf
  exact hfin.not_infinite inferInstance

/-- Wazewski's universal dendrite is not countable dense homogeneous: its countable branch set is
preserved by every autohomeomorphism, while its complement is dense and separable. -/
theorem universalDendrite_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace UniversalDendriteConstruction.Space := by
  let _ : MetricSpace UniversalDendriteConstruction.Space :=
    TopologicalSpace.metrizableSpaceMetric UniversalDendriteConstruction.Space
  have _ : SecondCountableTopology UniversalDendriteConstruction.Space :=
    UniversalDendriteConstruction.secondCountableTopology
  intro ⟨hcdh⟩
  have hcompl_dense : Dense (UniversalDendriteConstruction.retainedPortsᶜ) := by
    have _ : Countable UniversalDendriteConstruction.retainedPorts :=
      UniversalDendriteConstruction.countable_retainedPorts.to_subtype
    have hEq : (UniversalDendriteConstruction.retainedPortsᶜ :
        Set UniversalDendriteConstruction.Space) =
        ⋂ c : UniversalDendriteConstruction.retainedPorts, ({c.val}ᶜ) := by
      ext x
      simp only [mem_compl_iff, mem_iInter, mem_singleton_iff]
      exact ⟨fun hx c hEq ↦ hx (hEq ▸ c.property), fun h hx ↦ h ⟨x, hx⟩ rfl⟩
    rw [hEq]
    refine dense_iInter_of_isOpen (fun c ↦ isClosed_singleton.isOpen_compl) fun c ↦ ?_
    rw [dense_iff_closure_eq]
    by_contra hne
    have hnot : c.val ∉ closure ({c.val}ᶜ : Set UniversalDendriteConstruction.Space) := by
      intro hc
      apply hne
      apply eq_univ_of_forall fun y ↦ ?_
      by_cases hy : y = c.val
      · exact hy ▸ hc
      · exact subset_closure hy
    have hclopen : IsClopen ({c.val} : Set UniversalDendriteConstruction.Space) := by
      refine ⟨isClosed_singleton, ?_⟩
      have hopen : IsOpen (closure ({c.val}ᶜ : Set UniversalDendriteConstruction.Space))ᶜ :=
        isClosed_closure.isOpen_compl
      have hsub : (closure ({c.val}ᶜ : Set UniversalDendriteConstruction.Space))ᶜ = {c.val} := by
        ext y
        simp only [mem_compl_iff, mem_singleton_iff]
        exact ⟨fun hy ↦ by_contra fun hne' ↦ hy (subset_closure hne'), fun h ↦ h ▸ hnot⟩
      rwa [← hsub]
    rcases isClopen_iff.1 hclopen with hemp | huniv
    · exact (singleton_nonempty c.val).ne_empty hemp
    · obtain ⟨a, b, hab⟩ := exists_pair_ne UniversalDendriteConstruction.Space
      have ha : a = c.val := mem_singleton_iff.1 (huniv ▸ mem_univ a)
      have hb : b = c.val := mem_singleton_iff.1 (huniv ▸ mem_univ b)
      exact hab (ha.trans hb.symm)
  obtain ⟨S, hSc, hSd⟩ :=
    TopologicalSpace.exists_countable_dense (UniversalDendriteConstruction.retainedPortsᶜ :
      Set UniversalDendriteConstruction.Space)
  let D₂ : Set UniversalDendriteConstruction.Space := Subtype.val '' S
  have hD₂c : D₂.Countable := hSc.image Subtype.val
  have hD₂sub : D₂ ⊆ UniversalDendriteConstruction.retainedPortsᶜ := by
    rintro _ ⟨x, -, rfl⟩; exact x.property
  have hD₂d : Dense D₂ := by
    rw [dense_iff_closure_eq]
    have h1 : (UniversalDendriteConstruction.retainedPortsᶜ :
        Set UniversalDendriteConstruction.Space) ⊆ closure D₂ := by
      intro x hx
      have hxcl : (⟨x, hx⟩ : (UniversalDendriteConstruction.retainedPortsᶜ :
          Set UniversalDendriteConstruction.Space)) ∈ closure S := hSd _
      exact image_closure_subset_closure_image continuous_subtype_val (mem_image_of_mem _ hxcl)
    exact eq_univ_of_univ_subset (hcompl_dense.closure_eq ▸ closure_minimal h1 isClosed_closure)
  let p : UniversalDendriteConstruction.Space :=
    UniversalDendriteConstruction.retained 0 ((UniversalDendriteConstruction.stage 0).port 0)
  have hp : p ∈ UniversalDendriteConstruction.retainedPorts :=
    mem_iUnion.2 ⟨0, mem_range_self 0⟩
  let D₁ : Set UniversalDendriteConstruction.Space := insert p D₂
  obtain ⟨h, hh⟩ := hcdh D₁ D₂ (hD₂c.insert p) (hD₂d.mono (subset_insert p D₂)) hD₂c hD₂d
  have hhp_mem : h p ∈ D₂ := hh ▸ mem_image_of_mem h (mem_insert p D₂)
  have hhp_not : h p ∉ UniversalDendriteConstruction.retainedPorts := hD₂sub hhp_mem
  have hinf : Infinite (ConnectedComponents ({p}ᶜ : Set UniversalDendriteConstruction.Space)) :=
    (UniversalDendriteConstruction.infinite_components_iff_retainedPort p).2 hp
  have hfin : Finite (ConnectedComponents ({h p}ᶜ : Set UniversalDendriteConstruction.Space)) :=
    (UniversalDendriteConstruction.nonport_atMostTwo hhp_not).finite
  have _ : Infinite (ConnectedComponents ({h p}ᶜ : Set UniversalDendriteConstruction.Space)) :=
    (Equiv.infinite_iff (punctureComponentsEquiv h p)).1 hinf
  exact hfin.not_infinite inferInstance

/-- Wazewski's universal dendrite does not embed into `ℝ`: any connected subspace of `ℝ` has at
most two complementary components at every point, whereas branch points have infinitely many. -/
theorem universalDendrite_not_embeddableInRealLine :
    ¬EmbeddableInRealLine UniversalDendriteConstruction.Space := by
  rintro ⟨f, hf⟩
  let p : UniversalDendriteConstruction.Space :=
    UniversalDendriteConstruction.retained 0 ((UniversalDendriteConstruction.stage 0).port 0)
  have hp : p ∈ UniversalDendriteConstruction.retainedPorts :=
    mem_iUnion.2 ⟨0, mem_range_self 0⟩
  have hinf : Infinite (ConnectedComponents ({p}ᶜ : Set UniversalDendriteConstruction.Space)) :=
    (UniversalDendriteConstruction.infinite_components_iff_retainedPort p).2 hp
  let fp : range f := ⟨f p, mem_range_self p⟩
  have hinf' : Infinite (ConnectedComponents ({fp}ᶜ : Set (range f))) :=
    (Equiv.infinite_iff (punctureComponentsEquiv hf.toHomeomorph p)).1 hinf
  have hSconn : IsPreconnected (range f) := isPreconnected_range hf.continuous
  let L : Set ({fp}ᶜ : Set (range f)) := {y | y.val.val < f p}
  let R : Set ({fp}ᶜ : Set (range f)) := {y | f p < y.val.val}
  have hLconn : IsPreconnected L := by
    have hind : Topology.IsInducing (fun y : ({fp}ᶜ : Set (range f)) ↦ y.val.val) :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    rw [← hind.isPreconnected_image (s := L)]
    have himg : (fun y : ({fp}ᶜ : Set (range f)) ↦ y.val.val) '' L = range f ∩ Iio (f p) := by
      ext t
      simp only [L, mem_image, mem_inter_iff, mem_Iio]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.val.property, hy⟩
      · rintro ⟨htf, hlt⟩
        exact ⟨⟨⟨t, htf⟩, fun hEq ↦ hlt.ne (congrArg Subtype.val hEq)⟩, hlt, rfl⟩
    rw [himg]
    exact (hSconn.ordConnected.inter ordConnected_Iio).isPreconnected
  have hRconn : IsPreconnected R := by
    have hind : Topology.IsInducing (fun y : ({fp}ᶜ : Set (range f)) ↦ y.val.val) :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    rw [← hind.isPreconnected_image (s := R)]
    have himg : (fun y : ({fp}ᶜ : Set (range f)) ↦ y.val.val) '' R = range f ∩ Ioi (f p) := by
      ext t
      simp only [R, mem_image, mem_inter_iff, mem_Ioi]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.val.property, hy⟩
      · rintro ⟨htf, hgt⟩
        exact ⟨⟨⟨t, htf⟩, fun hEq ↦ hgt.ne' (congrArg Subtype.val hEq)⟩, hgt, rfl⟩
    rw [himg]
    exact (hSconn.ordConnected.inter ordConnected_Ioi).isPreconnected
  have hcov : ∀ y : ({fp}ᶜ : Set (range f)), y ∈ L ∨ y ∈ R := fun y ↦
    lt_or_gt_of_ne (fun hEq ↦ y.property (Subtype.ext hEq))
  have hsub_fin : (univ : Set (ConnectedComponents ({fp}ᶜ : Set (range f)))).Finite := by
    let g : Bool → Set (ConnectedComponents ({fp}ᶜ : Set (range f))) := fun b ↦
      if b then ConnectedComponents.mk '' L else ConnectedComponents.mk '' R
    have hcov_cc : univ ⊆ g true ∪ g false := by
      intro c _
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      rcases hcov y with hL | hR
      · exact Or.inl ⟨y, hL, rfl⟩
      · exact Or.inr ⟨y, hR, rfl⟩
    have hsubL : (ConnectedComponents.mk '' L).Subsingleton := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ConnectedComponents.coe_eq_coe.2
        (connectedComponent_eq (hLconn.subset_connectedComponent ha hb))
    have hsubR : (ConnectedComponents.mk '' R).Subsingleton := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ConnectedComponents.coe_eq_coe.2
        (connectedComponent_eq (hRconn.subset_connectedComponent ha hb))
    exact (hsubL.finite.union hsubR.finite).subset hcov_cc
  have hfin : Finite (ConnectedComponents ({fp}ᶜ : Set (range f))) :=
    Set.finite_univ_iff.1 hsub_fin
  exact hfin.not_infinite hinf'

end PolishSpaceEvaluations

end TopologyByExample.PolishSpaces
