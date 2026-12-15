/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14AngularCovarianceAxisMass
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Eq14 Angular Covariance Overlap Integral -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate ENNReal Pointwise

namespace C181Broader

/-- Literal positive translation appearing in the physical covariance overlap. -/
theorem eq14_mem_translated_aperture {d : ℕ} (H : Set (PhysicalSpace d))
    (x z : PhysicalSpace d) : x ∈ z +ᵥ H ↔ x - z ∈ H := by
  change (∃ y ∈ H, z + y = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [add_comm z y, add_sub_cancel_right] using hy
  · intro hx
    exact ⟨x - z, hx, by rw [add_comm z, sub_add_cancel]⟩

/-- Actual restricted double integral on the same aperture. The physical
change of variable x−y uses translation and reflection invariance of Haar. -/
theorem eq14_spatial_difference_aperture_overlap {d : ℕ} (H : Set (PhysicalSpace d))
    (hH : MeasurableSet H) [IsFiniteMeasure (volume.restrict H)]
    (w : PhysicalSpace d → ℝ) (hw : Integrable w volume) :
    (∫ x in H, ∫ y in H, w (x - y)) =
      ∫ z, w z * volume.real (H ∩ (z +ᵥ H)) := by
  let W := volume.restrict H
  let S : Set (PhysicalSpace d × PhysicalSpace d) := {p | p.1 - p.2 ∈ H}
  let G := S.indicator (fun p : PhysicalSpace d × PhysicalSpace d => w p.2)
  have hS : MeasurableSet S := hH.preimage (measurable_fst.sub measurable_snd)
  have hIG : Integrable G (W.prod volume) := by
    refine Integrable.indicator ?_ hS
    simpa only [one_mul] using (integrable_const (μ := W) (1 : ℝ)).mul_prod hw
  have hInner (x : PhysicalSpace d) :
      (∫ y in H, w (x - y)) = ∫ z, G (x, z) := by
    rw [← integral_indicator hH]
    let t := H.indicator (fun y : PhysicalSpace d => w (x - y))
    change (∫ y, t y) = _
    calc
      _ = ∫ z, t (x-z) := (integral_sub_left_eq_self t volume x).symm
      _ = _ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        change H.indicator (fun y => w (x - y)) (x-z) =
          S.indicator (fun p => w p.2) (x, z)
        by_cases hz : x-z ∈ H
        · have hz' : (x, z) ∈ S := hz
          rw [indicator_of_mem hz, indicator_of_mem hz', sub_sub_cancel]
        · have hz' : (x, z) ∉ S := hz
          rw [indicator_of_notMem hz, indicator_of_notMem hz']
  have hOverlap (z : PhysicalSpace d) :
      (∫ x, G (x, z) ∂W) = w z * volume.real (H ∩ (z +ᵥ H)) := by
    have hT : MeasurableSet (z +ᵥ H) := by
      have heq : z +ᵥ H = (fun x : PhysicalSpace d => x-z) ⁻¹' H := by
        ext x
        exact eq14_mem_translated_aperture H x z
      rw [heq]
      exact hH.preimage (measurable_id.sub measurable_const)
    have hI : (fun x => G (x, z)) = (z +ᵥ H).indicator (fun _ => w z) := by
      funext x
      change S.indicator (fun p => w p.2) (x, z) = (z +ᵥ H).indicator (fun _ => w z) x
      by_cases hx : x-z ∈ H
      · have hxs : (x, z) ∈ S := hx
        rw [indicator_of_mem hxs, indicator_of_mem ((eq14_mem_translated_aperture H x z).2 hx)]
      · have hxs : (x, z) ∉ S := hx
        rw [indicator_of_notMem hxs, indicator_of_notMem (fun h => hx
          ((eq14_mem_translated_aperture H x z).1 h))]
    rw [hI, integral_indicator hT, integral_const, smul_eq_mul]
    change ((volume.restrict H).restrict (z +ᵥ H)).real univ * w z =
      w z * volume.real (H ∩ (z +ᵥ H))
    rw [measureReal_restrict_apply_univ, measureReal_restrict_apply hT,
      inter_comm (z +ᵥ H) H, mul_comm]
  calc
    _ = ∫ x, (∫ z, G (x, z) ∂(volume : Measure (PhysicalSpace d))) ∂W :=
      integral_congr_ae (μ := W) (Eventually.of_forall hInner)
    _ = ∫ z, (∫ x, G (x, z) ∂W) ∂(volume : Measure (PhysicalSpace d)) :=
      integral_integral_swap (f := fun x z => G (x, z)) hIG
    _ = _ := integral_congr_ae (Eventually.of_forall hOverlap)

/-- The angular covariance is Hermitian as a pointwise actual aperture
kernel; this changes the acquisition integral to the positive overlap sign. -/
theorem eq14_angular_count_covariance_conj {d : ℕ} (F : Set (PhysicalSpace d)) (x y :
  PhysicalSpace d) :
    eq10AngularCountKernel F x y = conj (eq10AngularCountKernel F y x) := by
  rw [← eq10True_observation_angular F x y, ← eq10True_observation_angular F y x]
  unfold C182TriadOp.Kernel.observationKernel
  rw [← integral_conj]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  change _ = conj ((eq10PhysicalSynthesis d).amp p y * conj ((eq10PhysicalSynthesis d).amp p x))
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- The native angular covariance energy, in the exact signed overlap form
consumed by the manuscript's variance identity. -/
theorem eq14_angular_covariance_overlap_integral {d : ℕ} (F H : Set (PhysicalSpace d))
    (hF : MeasurableSet F) (hH : MeasurableSet H)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict H)] :
    (∫ x in H, ∫ y in H, ‖eq10AngularCountKernel F x y‖ ^ 2) =
      ∫ z, ‖eq10AngularCountKernel F 0 z‖ ^ 2 * volume.real (H ∩ (z +ᵥ H)) := by
  calc
    _ = ∫ x in H, ∫ y in H, ‖eq10AngularCountKernel F 0 (x-y)‖ ^ 2 := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      change ‖eq10AngularCountKernel F x y‖ ^ 2 = ‖eq10AngularCountKernel F 0 (x-y)‖ ^ 2
      rw [eq14_angular_count_covariance_conj F x y, Complex.norm_conj,
        eq14_angular_count_covariance_sub F y x]
    _ = _ := eq14_spatial_difference_aperture_overlap H hH _
      (eq14_angular_covariance_axis_mass F hF).1

end C181Broader
