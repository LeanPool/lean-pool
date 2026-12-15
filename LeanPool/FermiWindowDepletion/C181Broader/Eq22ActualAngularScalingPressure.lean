/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq22ActualAngularScalingKernel
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16ActualNativeNegativePressureLimit
import all LeanPool.C182DirectionalRank.Fredholm.OrderedGram
import all LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Eq22 Actual Angular Scaling Pressure -/

public section
noncomputable section
open Set Filter MeasureTheory C182Fredholm
open scoped ENNReal Pointwise InnerProductSpace Topology

namespace C181Broader

/-- Native n-body coefficient invariant under joint frequency/space
rescaling: the real determinant b^(d*n) exactly cancels the true
configuration Haar Jacobian. No limits or separability are used. -/
theorem eq22_actual_angular_coefficient_scale {d : ℕ} (F H : Set (PhysicalSpace d))
    {b : ℝ} (hb : 0 < b) (n : ℕ) :
    coefficient (volume.restrict H) (eq10AngularCountKernel (b • F)) n =
      coefficient (volume.restrict (b • H)) (eq10AngularCountKernel F) n := by
  classical
  let f (p : Fin n → PhysicalSpace d) := (corr (eq10AngularCountKernel F) p).re
  have hCorr (p : Fin n → PhysicalSpace d) :
      (corr (eq10AngularCountKernel (b • F)) p).re = b^(d * n) * f (b • p) := by
    let B := Matrix.of (fun i j : Fin n => eq10AngularCountKernel F (b • p i) (b • p j))
    have hM : Matrix.of (fun i j : Fin n => eq10AngularCountKernel (b • F) (p i) (p j)) =
        ((b^d : ℝ) : ℂ) • B := by
      ext i j
      rw [Matrix.of_apply, Matrix.smul_apply]
      change _ = ((b^d : ℝ) : ℂ) • eq10AngularCountKernel F (b • p i) (b • p j)
      rw [eq22_actual_angular_kernel_scale F hb, Complex.real_smul, smul_eq_mul]
    change _ = b^(d * n) * B.det.re
    unfold corr
    rw [hM, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, ← pow_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold coefficient
  congr 1
  calc
    _ = ∫ p : Fin n → PhysicalSpace d, b^(d * n) * f (b • p)
        ∂Measure.pi (fun _ => volume.restrict H) := integral_congr_ae (Eventually.of_forall hCorr)
    _ = _ := by
      rw [integral_const_mul, eq22_native_configuration_integral_scale H hb,
        ← mul_assoc, mul_inv_cancel₀ (pow_pos hb _).ne', one_mul]

/-- Exact original angular series before taking any limit. This includes
the physical hard hole and every genuine soft field value. -/
theorem eq22_actual_angular_series_scale {d : ℕ} (F H : Set (PhysicalSpace d))
    {b : ℝ} (hb : 0 < b) (z : ℝ) :
    eq10AngularSeries (b • F) H z = eq10AngularSeries F (b • H) z := by
  unfold eq10AngularSeries
  exact tsum_congr (fun n => by rw [eq22_actual_angular_coefficient_scale F H hb n])

private theorem eq22_actual_pressure_radius_change {d : ℕ} {b P Pb : ℝ} (hb : 0 < b)
    (f fb : ℝ → ℝ) (hf : Tendsto (fun R => f R / R ^ (d + 1)) atTop (𝓝 P))
    (hfb : Tendsto (fun R => fb R / R ^ (d + 1)) atTop (𝓝 Pb))
    (he : ∀ R, fb R = f (b * R)) :
    Pb = b^(d + 1) * P := by
  have hr : Tendsto (fun R : ℝ => b * R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).2 tendsto_id
  have hm := (hf.comp hr).const_mul (b^(d + 1))
  apply tendsto_nhds_unique hfb
  apply hm.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  change b^(d + 1) * (f (b * R) / (b * R)^(d + 1)) = fb R / R^(d + 1)
  rw [he, mul_pow]
  field_simp [hb.ne', (zero_lt_one.trans_le hR).ne']

/-- Eq. (22), frequency-body dilation and field scaled together, for the
actual original native all-real angular pressure limits. -/
theorem eq22_actual_native_negative_pressure_scale {d : ℕ} (A F : Set (PhysicalSpace d))
    {b w P Pb : ℝ} (hb : 0 < b)
    (hF : Tendsto (fun R : ℝ => -Real.log (eq10AngularSeries F (R • A)
      (Real.exp (-w * R))) / R^(d + 1)) atTop (𝓝 P))
    (hbF : Tendsto (fun R : ℝ => -Real.log (eq10AngularSeries (b • F) (R • A)
      (Real.exp (-(b * w) * R))) / R^(d + 1)) atTop (𝓝 Pb)) :
    Pb = b^(d + 1) * P := by
  apply eq22_actual_pressure_radius_change (d:=d) hb
    (fun R => -Real.log (eq10AngularSeries F (R • A) (Real.exp (-w * R))))
    (fun R => -Real.log (eq10AngularSeries (b • F) (R • A) (Real.exp (-(b * w) * R))))
    hF hbF
  intro R
  rw [eq22_actual_angular_series_scale F (R • A) hb, smul_smul,
    show -(b * w) * R = -w * (b * R) by ring]

/-- The exact spatial-body variant of Eq. (22) needs only the genuine
radius reparameterization: R·(bA)=(bR)·A. -/
theorem eq22_actual_native_negative_pressure_spatial_scale {d : ℕ} (A F : Set (PhysicalSpace d))
    {b w P Pb : ℝ} (hb : 0 < b)
    (hF : Tendsto (fun R : ℝ => -Real.log (eq10AngularSeries F (R • A)
      (Real.exp (-w * R))) / R^(d + 1)) atTop (𝓝 P))
    (hbF : Tendsto (fun R : ℝ => -Real.log (eq10AngularSeries F (R • (b • A))
      (Real.exp (-(b * w) * R))) / R^(d + 1)) atTop (𝓝 Pb)) :
    Pb = b^(d + 1) * P := by
  apply eq22_actual_pressure_radius_change (d:=d) hb
    (fun R => -Real.log (eq10AngularSeries F (R • A) (Real.exp (-w * R))))
    (fun R => -Real.log (eq10AngularSeries F (R • (b • A)) (Real.exp (-(b * w) * R))))
    hF hbF
  intro R
  rw [smul_smul, mul_comm R b, show -(b * w) * R = -w * (b * R) by ring]

end C181Broader
