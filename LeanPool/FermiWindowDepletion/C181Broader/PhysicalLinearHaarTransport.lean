/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularCountKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FunProp

/-! # Physical Linear Haar Transport -/

public section
noncomputable section
open Set MeasureTheory
namespace C181Broader

/-- The absolute real determinant of the spatial linear equivalence. -/
@[expose] def linearBodyJac {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d) :=
  |LinearMap.det (M : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d)|

/-- Restricted physical Haar measure of the true linear image, for arbitrary
sets. Absolute determinant appears, not signed determinant or determinant
squared. This equality is all orders' common Jacobian. -/
theorem physical_image_restrict_haar {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d)
    (A : Set (PhysicalSpace d)) : volume.restrict (M '' A)=
      ENNReal.ofReal (linearBodyJac M) • (volume.restrict A).map M := by
  ext s hs
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul, Measure.map_apply M.continuous.measurable
    hs,
    Measure.restrict_apply (M.continuous.measurable hs)]
  have id : s ∩ M '' A = M '' ((M ⁻¹' s) ∩ A) := by
    ext y
    constructor
    · rintro ⟨h, x, a, rfl⟩
      exact ⟨x, ⟨h, a⟩, rfl⟩
    · rintro ⟨x, ⟨h, a⟩, rfl⟩
      exact ⟨h, ⟨x, a, rfl⟩⟩
  rw [id, Measure.addHaar_image_continuousLinearEquiv]
  rfl

/-- All-order array transformation with the correct nth power of a ONE-body
Jacobian, including the empty array. Applies to arbitrary integrands by using
a genuine measurable equivalence after the Haar change of variables. -/
theorem physical_image_integral_pi {d n : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d)
    (A : Set (PhysicalSpace d)) (ac : IsCompact A) (f : (Fin n → PhysicalSpace d) → ℝ) :
    (∫ x, f x ∂Measure.pi (fun _ : Fin n => volume.restrict (M '' A))) =
     (linearBodyJac M)^n * ∫ x, f (fun i => M (x i)) ∂Measure.pi (fun _ : Fin n => volume.restrict
       A) := by
  classical
  let ν : Measure (PhysicalSpace d) := volume.restrict A
  let νimage : Measure (PhysicalSpace d) := volume.restrict (M '' A)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr ac.measure_ne_top
  let : IsFiniteMeasure νimage := isFiniteMeasure_restrict.mpr (ac.image
    M.continuous).measure_ne_top
  let e := M.toHomeomorph.toMeasurableEquiv
  let g : (Fin n → PhysicalSpace d) ≃ᵐ (Fin n → PhysicalSpace d) := MeasurableEquiv.piCongrRight
    (fun _ => e)
  let c := ENNReal.ofReal (linearBodyJac M)
  have base : νimage=c • ν.map M := physical_image_restrict_haar M A
  have arr : Measure.pi (fun _ : Fin n => νimage)= c^n • (Measure.pi (fun _ : Fin n => ν)).map g
    := by
    apply Measure.pi_eq
    intro s hs
    rw [smul_apply, smul_eq_mul, Measure.map_apply g.measurable (.univ_pi hs)]
    have pre : g ⁻¹' univ.pi s=univ.pi (fun i => M ⁻¹' s i) := by
      ext x
      change (∀ i ∈ (univ : Set (Fin n)), M (x i) ∈ s i) ↔ ∀ i ∈ (univ : Set (Fin n)), M (x i) ∈
        s i
      rfl
    rw [pre, Measure.pi_pi]
    simp only [base, smul_apply, smul_eq_mul, Measure.map_apply M.continuous.measurable (hs _),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (∫ x, f x ∂Measure.pi (fun _ : Fin n => νimage)) = _
  have scalar : c.toReal=linearBodyJac M := ENNReal.toReal_ofReal (abs_nonneg _)
  rw [arr, integral_smul_measure, integral_map_equiv, ENNReal.toReal_pow]
  change c.toReal^n * (∫ x, f (fun i => M (x i)) ∂Measure.pi (fun _ : Fin n => ν)) = _
  rw [scalar]

end C181Broader
