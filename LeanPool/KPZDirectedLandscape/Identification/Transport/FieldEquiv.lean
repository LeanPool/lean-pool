/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.Identification.Transport.Coordinates
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Measure.Restrict

/-!
# The A-K4 transport of landscapes and their laws

Precomposition with the coordinate homeomorphism `r4upHomeomorph` is a homeomorphism, hence
a measurable equivalence, between DOV landscapes `C(DirectedLandscapeDomain, ℝ)` and fields
`Field = C(R4up, ℝ)`. Its forward map is the frozen `dovToField`. Consequently `dovFieldLaw`
can be evaluated on every set, almost-sure statements transfer in both directions, and
`dovFieldLaw` is injective.
-/

public section

open MeasureTheory

namespace KPZIdentification.Transport

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft

/-- The inverse of `dovToField`: a field read in DOV coordinates. -/
@[expose] def fieldToDOV : C(Field, C(DirectedLandscapeDomain, ℝ)) :=
  ContinuousMap.compRightContinuousMap ℝ dovToR4up

/-- `fieldToDOV K` at DOV's `![x, y, s, t]` is `K` at the field-space point `(x, s, y, t)`. -/
@[simp] theorem fieldToDOV_continuumMetricPoint (K : Field) (x y s t : ℝ) (h : s < t) :
    fieldToDOV K (continuumMetricPoint x y s t h) = K ⟨(x, s, y, t), h⟩ :=
  rfl

theorem fieldToDOV_apply (K : Field) (u : DirectedLandscapeDomain) :
    fieldToDOV K u = K (dovToR4up u) :=
  rfl

@[simp] theorem fieldToDOV_dovToField (g : C(DirectedLandscapeDomain, ℝ)) :
    fieldToDOV (dovToField g) = g := by
  ext u
  change g (r4upToDOV (dovToR4up u)) = g u
  rw [r4upToDOV_dovToR4up]

@[simp] theorem dovToField_fieldToDOV (K : Field) : dovToField (fieldToDOV K) = K :=
  rfl

/-- `dovToField` is a homeomorphism of the landscape spaces. -/
@[expose] def dovFieldHomeomorph : C(DirectedLandscapeDomain, ℝ) ≃ₜ Field where
  toFun := dovToField
  invFun := fieldToDOV
  left_inv := fieldToDOV_dovToField
  right_inv := dovToField_fieldToDOV
  continuous_toFun := dovToField.continuous
  continuous_invFun := fieldToDOV.continuous

@[simp] theorem coe_dovFieldHomeomorph : ⇑dovFieldHomeomorph = dovToField :=
  rfl

@[simp] theorem coe_dovFieldHomeomorph_symm : ⇑dovFieldHomeomorph.symm = fieldToDOV :=
  rfl

theorem dovToField_injective : Function.Injective dovToField :=
  dovFieldHomeomorph.injective

theorem dovToField_surjective : Function.Surjective dovToField :=
  dovFieldHomeomorph.surjective

/-- `dovToField` is a measurable equivalence for the Borel σ-algebras. -/
@[expose] noncomputable def dovFieldMeasurableEquiv :
    C(DirectedLandscapeDomain, ℝ) ≃ᵐ Field :=
  dovFieldHomeomorph.toMeasurableEquiv

@[simp] theorem coe_dovFieldMeasurableEquiv : ⇑dovFieldMeasurableEquiv = dovToField :=
  rfl

@[simp] theorem coe_dovFieldMeasurableEquiv_symm :
    ⇑dovFieldMeasurableEquiv.symm = fieldToDOV :=
  rfl

theorem measurableEmbedding_dovToField : MeasurableEmbedding dovToField :=
  dovFieldHomeomorph.measurableEmbedding

theorem measurable_fieldToDOV : Measurable fieldToDOV :=
  fieldToDOV.continuous.measurable

/-- The underlying measure of `dovFieldLaw P`. -/
theorem toMeasure_dovFieldLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) :
    (dovFieldLaw P : Measure Field) =
      (P : Measure C(DirectedLandscapeDomain, ℝ)).map dovToField :=
  rfl

/-- `dovFieldLaw P` of an arbitrary (not necessarily measurable) set of fields. -/
theorem dovFieldLaw_apply (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (S : Set Field) :
    (dovFieldLaw P : Measure Field) S =
      (P : Measure C(DirectedLandscapeDomain, ℝ)) (dovToField ⁻¹' S) :=
  measurableEmbedding_dovToField.map_apply _ S

/-- The real-valued form of `dovFieldLaw_apply`. -/
theorem dovFieldLaw_real (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (S : Set Field) :
    (dovFieldLaw P : Measure Field).real S =
      (P : Measure C(DirectedLandscapeDomain, ℝ)).real (dovToField ⁻¹' S) := by
  simp only [measureReal_def, dovFieldLaw_apply]

/-- Almost-sure statements about `dovFieldLaw P` are almost-sure statements about `P`. -/
theorem ae_dovFieldLaw_iff (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    {p : Field → Prop} :
    (∀ᵐ K ∂(dovFieldLaw P : Measure Field), p K) ↔
      ∀ᵐ g ∂(P : Measure C(DirectedLandscapeDomain, ℝ)), p (dovToField g) :=
  measurableEmbedding_dovToField.ae_map_iff

/-- Pushing `dovFieldLaw P` forward by a map of fields is pushing `P` by the composite. -/
theorem map_dovFieldLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    {β : Type*} [MeasurableSpace β] {F : Field → β} (hF : Measurable F) :
    (dovFieldLaw P : Measure Field).map F =
      (P : Measure C(DirectedLandscapeDomain, ℝ)).map (F ∘ dovToField) := by
  rw [toMeasure_dovFieldLaw, Measure.map_map hF measurableEmbedding_dovToField.measurable]

/-- Reading `dovFieldLaw P` back in DOV coordinates recovers `P`. -/
theorem map_fieldToDOV_dovFieldLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) :
    (dovFieldLaw P).map fieldToDOV = P := by
  apply Subtype.ext
  change (dovFieldLaw P : Measure Field).map fieldToDOV = (P : Measure _)
  rw [map_dovFieldLaw P measurable_fieldToDOV]
  have hid : fieldToDOV ∘ dovToField = id := funext fieldToDOV_dovToField
  rw [hid, Measure.map_id]

/-- Reading a field law in DOV coordinates and transporting it back is the identity. -/
theorem dovFieldLaw_map_fieldToDOV (μ : FieldLaw) : dovFieldLaw (μ.map fieldToDOV) = μ := by
  apply Subtype.ext
  change ((μ : Measure Field).map fieldToDOV).map dovToField = (μ : Measure Field)
  rw [Measure.map_map measurableEmbedding_dovToField.measurable measurable_fieldToDOV]
  have hid : dovToField ∘ fieldToDOV = id := funext dovToField_fieldToDOV
  rw [hid, Measure.map_id]

theorem dovFieldLaw_injective : Function.Injective dovFieldLaw := by
  intro P Q h
  rw [← map_fieldToDOV_dovFieldLaw P, h, map_fieldToDOV_dovFieldLaw]

theorem dovFieldLaw_surjective : Function.Surjective dovFieldLaw :=
  fun μ => ⟨μ.map fieldToDOV, dovFieldLaw_map_fieldToDOV μ⟩

/-- A field law is `dovFieldLaw P` exactly when, read in DOV coordinates, it is `P`. -/
theorem eq_dovFieldLaw_iff (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    (μ : FieldLaw) :
    μ = dovFieldLaw P ↔ μ.map fieldToDOV = P := by
  constructor
  · rintro rfl
    exact map_fieldToDOV_dovFieldLaw P
  · rintro rfl
    exact (dovFieldLaw_map_fieldToDOV μ).symm

end KPZIdentification.Transport

end
