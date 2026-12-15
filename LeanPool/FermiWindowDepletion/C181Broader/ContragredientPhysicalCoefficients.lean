/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalLinearHaarTransport
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalInverseTranspose
public import LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
import all LeanPool.FermiWindowDepletion.C181Broader.TruePhysicalCoefficientExchange
import Mathlib.Tactic.Ring

/-! # Contragredient Physical Coefficients -/

public section
noncomputable section
open Set MeasureTheory C182Fredholm
open scoped InnerProductSpace Pointwise
namespace C181Broader

/-- Exact physical covariance kernel after contragredient changes of variables;
the |det M|^{-1} factor here will be canceled by the observed n-fold Jacobian. -/
theorem angularKernel_contragredient {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d)
    (F : Set (PhysicalSpace d)) (x y : PhysicalSpace d) :
    eq10AngularCountKernel ((physicalInverseTranspose M) '' F) (M x) (M y) =
    ((linearBodyJac M)⁻¹ : ℝ) • eq10AngularCountKernel F x y := by
  let N := physicalInverseTranspose M
  let f (p : PhysicalSpace d) := Complex.exp (↑(inner ℝ p (M x-M y)) * Complex.I)
  have one : (∫ p in (N '' F), f p) = (linearBodyJac N) • (∫ p in F, f (N p)) := by
    rw [physical_image_restrict_haar, integral_smul_measure]
    have nn : 0 ≤ linearBodyJac N := abs_nonneg _
    rw [ENNReal.toReal_ofReal nn]
    exact congrArg ((linearBodyJac N) • ·) (integral_map_equiv N.toHomeomorph.toMeasurableEquiv f)
  have phase (p : PhysicalSpace d) : f (N p)=Complex.exp (↑(inner ℝ p (x-y)) * Complex.I) := by
    unfold f
    rw [← map_sub, physicalInverseTranspose_pair]
  have reciprocal : linearBodyJac N=(linearBodyJac M)⁻¹ := physicalInverseTranspose_abs_det M
  change ((2 * Real.pi)^d)⁻¹ • (∫ p in N '' F, f p) = _
  rw [one, reciprocal]
  simp_rw [phase]
  rw [eq10AngularCountKernel, smul_comm]

/-- The actual order-n continuum determinant integrals are invariant, including
n=0 and orientation reversal. No spectral-equivalence assumption is imposed. -/
theorem true_contragredient_Fourier_coefficient {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d)
    (A F : Set (PhysicalSpace d)) (ac : IsCompact A) (n : ℕ) :
    coefficient (volume.restrict (M '' A)) (eq10AngularCountKernel ((physicalInverseTranspose M)
      '' F)) n =
      coefficient (volume.restrict A) (eq10AngularCountKernel F) n := by
  classical
  let N := physicalInverseTranspose M
  let b := linearBodyJac M
  have nz : b ≠ 0 := abs_ne_zero.mpr (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero
  let f (p : Fin n → PhysicalSpace d) := (corr (eq10AngularCountKernel (N '' F)) p).re
  let h (p : Fin n → PhysicalSpace d) := (corr (eq10AngularCountKernel F) p).re
  have per (v : Fin n → PhysicalSpace d) : f (fun i => M (v i))=(b⁻¹)^n * h v := by
    change (U22V.sampleDet (fun x y => eq10AngularCountKernel (N '' F) (M x) (M y)) v).re=_
    have kernel : (fun x y => eq10AngularCountKernel (N '' F) (M x) (M y)) =
        (fun x y => b⁻¹ • eq10AngularCountKernel F x y) := by
      funext x y
      exact angularKernel_contragredient M F x y
    rw [kernel]
    change (U22V.sampleDet (fun x y => (↑(b⁻¹) : ℂ) * eq10AngularCountKernel F x y) v).re =
      (b⁻¹)^n * (U22V.sampleDet (eq10AngularCountKernel F) v).re
    rw [sample_constant, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  change (∫ p, f p ∂Measure.pi (fun _ : Fin n => volume.restrict (M '' A))) / n.factorial=_
  rw [physical_image_integral_pi M A ac f]
  simp_rw [per]
  rw [integral_const_mul]
  change (b^n * ((b⁻¹)^n * (∫ p, h p ∂Measure.pi (fun _ : Fin n => volume.restrict A)))) /
    n.factorial =
    (∫ p, h p ∂Measure.pi (fun _ : Fin n => volume.restrict A)) / n.factorial
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ nz, one_pow, one_mul]

end C181Broader
