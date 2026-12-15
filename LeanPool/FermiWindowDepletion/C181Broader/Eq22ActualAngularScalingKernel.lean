/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularHardSoftAction
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp

/-! # Eq22 Actual Angular Scaling Kernel -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise InnerProductSpace

namespace C181Broader

/-- Original angular kernel under a positive homothety of the frequency
body, including the literal spatial dilation and native b^d factor. -/
theorem eq22_actual_angular_kernel_scale {d : ℕ} (F : Set (PhysicalSpace d))
    {b : ℝ} (hb : 0 < b) (x y : PhysicalSpace d) :
    eq10AngularCountKernel (b • F) x y = b^d • eq10AngularCountKernel F (b • x) (b • y) := by
  let φ (p : PhysicalSpace d) := Complex.exp (↑(inner ℝ p (x-y)) * Complex.I)
  have hj := Measure.setIntegral_comp_smul_of_pos volume φ F hb
  rw [finrank_euclideanSpace_fin] at hj
  have hPhase (p : PhysicalSpace d) :
      φ (b • p) = Complex.exp (↑(inner ℝ p (b • x-b • y)) * Complex.I) := by
    unfold φ
    rw [← smul_sub, real_inner_smul_left, real_inner_smul_right]
  have hBack : b^d • (∫ p in F, φ (b • p)) = ∫ p in b • F, φ p := by
    rw [hj, smul_smul, mul_inv_cancel₀ (pow_pos hb d).ne', one_smul]
  unfold eq10AngularCountKernel
  change ((2 * Real.pi)^d)⁻¹ • (∫ p in b • F, φ p) = _
  rw [← hBack, smul_smul, smul_smul, mul_comm ((2 * Real.pi)^d)⁻¹ (b^d)]
  simp_rw [hPhase]

private theorem eq22_configuration_box_scale {d n : ℕ} (H : Set (PhysicalSpace d))
    {b : ℝ} (hb : 0 < b) :
    b • (Set.univ.pi (fun _ : Fin n => H)) = Set.univ.pi (fun _ : Fin n => b • H) := by
  ext p
  rw [mem_smul_set_iff_inv_smul_mem₀ hb.ne']
  constructor
  · intro hp i hi
    rw [mem_smul_set_iff_inv_smul_mem₀ hb.ne']
    exact hp i hi
  · intro hp i hi
    change b⁻¹ • p i ∈ H
    exact (mem_smul_set_iff_inv_smul_mem₀ hb.ne' H (p i)).1 (hp i hi)

/-- Exact n-body restricted configuration Haar dilation. The compensating
exponent is n*d, including n=0 without a separate probability convention. -/
theorem eq22_native_configuration_integral_scale {d n : ℕ} (H : Set (PhysicalSpace d))
    {b : ℝ} (hb : 0 < b) (f : (Fin n → PhysicalSpace d) → ℝ) :
    (∫ p : Fin n → PhysicalSpace d, f (b • p)
      ∂Measure.pi (fun _ => volume.restrict H)) =
    (b^(d * n))⁻¹ * (∫ p : Fin n → PhysicalSpace d, f p
      ∂Measure.pi (fun _ => volume.restrict (b • H))) := by
  have hL : (volume : Measure (Fin n → PhysicalSpace d)).restrict
      (Set.univ.pi (fun _ : Fin n => H)) = Measure.pi (fun _ => volume.restrict H) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hR : (volume : Measure (Fin n → PhysicalSpace d)).restrict
      (Set.univ.pi (fun _ : Fin n => b • H)) = Measure.pi (fun _ => volume.restrict (b • H)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hDim : Module.finrank ℝ (Fin n → PhysicalSpace d) = d * n := by
    rw [Module.finrank_pi_fintype]
    simp only [finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id, mul_comm d n]
  rw [← hL, ← hR, Measure.setIntegral_comp_smul_of_pos volume f _ hb,
    hDim, eq22_configuration_box_scale H hb, smul_eq_mul]

end C181Broader
