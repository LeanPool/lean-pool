/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16ActualNativeNegativePressureLimit
import all LeanPool.C182DirectionalRank.Fredholm.OrderedGram
import all LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Eq16 Actual Angular Reflection -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate Topology

namespace C181Broader
open PhysicalKernelDeterminant C182Fredholm

/-- The printed angular frequency reflection conjugates the true kernel
pointwise, leaving the physical spatial aperture and Haar normalization
unchanged. No positive-field or torus replacement is involved. -/
theorem eq16_angular_count_kernel_reflect {d : ℕ} (F : Set (PhysicalSpace d))
    (hF : MeasurableSet F) (x y : PhysicalSpace d) :
    eq10AngularCountKernel (-F) x y = conj (eq10AngularCountKernel F x y) := by
  let φ (p : PhysicalSpace d) := Complex.exp (↑(inner ℝ p (x-y)) * Complex.I)
  have hh : MeasurableSet (-F) := hF.neg
  have hVar : (∫ p in -F, φ p) = ∫ p in F, φ (-p) := by
    rw [← integral_indicator hh, ← integral_indicator hF]
    calc
      _ = ∫ p, (-F).indicator φ (-p) := (integral_neg_eq_self ((-F).indicator φ) volume).symm
      _ = _ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro p
        change (-F).indicator φ (-p) = F.indicator (fun q => φ (-q)) p
        have hm : -p ∈ -F ↔ p ∈ F := by simp
        by_cases hp : p ∈ F
        · rw [indicator_of_mem (hm.mpr hp), indicator_of_mem hp]
        · rw [indicator_of_notMem (fun h => hp (hm.mp h)), indicator_of_notMem hp]
  have hφ (p : PhysicalSpace d) : φ (-p) = conj (φ p) := by
    unfold φ
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_left,
      Complex.ofReal_neg, neg_mul, mul_neg]
  change ((2 * Real.pi)^d)⁻¹ • (∫ p in -F, φ p) =
    conj (((2 * Real.pi)^d)⁻¹ • (∫ p in F, φ p))
  rw [hVar]
  simp_rw [hφ]
  rw [integral_conj, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- Full angular count series is invariant under original momentum-body
reflection at every scalar z, in particular for every negative field. -/
theorem eq16_actual_angular_series_reflect {d : ℕ} (F H : Set (PhysicalSpace d))
    (hF : MeasurableSet F) (z : ℝ) :
    eq10AngularSeries (-F) H z = eq10AngularSeries F H z := by
  classical
  unfold eq10AngularSeries
  apply tsum_congr
  intro n
  congr 1
  unfold coefficient
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  let B := Matrix.of (fun i j : Fin n => eq10AngularCountKernel F (p i) (p j))
  have hM : (Matrix.of (fun i j : Fin n => eq10AngularCountKernel (-F) (p i) (p j))) =
      B.map (starRingEnd ℂ) := by
    ext i j
    rw [Matrix.of_apply, Matrix.map_apply]
    exact eq16_angular_count_kernel_reflect F hF (p i) (p j)
  change ((Matrix.of fun i j : Fin n => eq10AngularCountKernel (-F) (p i) (p j)).det).re = B.det.re
  rw [hM]
  change (((starRingEnd ℂ).mapMatrix B).det).re = B.det.re
  exact (congrArg Complex.re ((starRingEnd ℂ).map_det B).symm).trans (Complex.conj_re _)

/-- Native reflection transports the genuine fixed-body negative
pressure limit, not an assumed equality of possibly distinct profiles. -/
theorem eq16_actual_negative_pressure_reflect {d : ℕ} (F A : Set (PhysicalSpace d))
    (hF : MeasurableSet F) {w Pf Pm : ℝ}
    (hf : Tendsto (fun R : ℝ => -Real.log (eq10AngularSeries F (R • A)
      (Real.exp (-w * R))) / R^(d + 1)) atTop (𝓝 Pf))
    (hm : Tendsto (fun R : ℝ => -Real.log (eq10AngularSeries (-F) (R • A)
      (Real.exp (-w * R))) / R^(d + 1)) atTop (𝓝 Pm)) :
    Pm = Pf := by
  simp_rw [eq16_actual_angular_series_reflect F _ hF] at hm
  exact tendsto_nhds_unique hm hf

end C181Broader
