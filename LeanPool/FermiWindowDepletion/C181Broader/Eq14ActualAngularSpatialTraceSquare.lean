/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14OriginalPhysicalSpatialTrace
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularCountKernel
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Eq14 Actual Angular Spatial Trace Square -/

public section
noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap C182TriadOp
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace C181Broader

/-- The literal angular count covariance is continuous and bounded on the
actual physical aperture. As an integral kernel its input is y, output is x. -/
@[expose] def eq14ActualAngularSpatialKernel {d : ℕ} (F : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] :
    C182TriadOp.Kernel (PhysicalSpace d) (PhysicalSpace d) := by
  let Q := volume.restrict (eq10CycleBand F)
  let K := eq10PhysicalSynthesis d
  have hp (p x : PhysicalSpace d) : ‖K.amp p x‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hpl (x y : PhysicalSpace d) :
      eq10AngularCountKernel F x y = ∫ p, K.amp p x * conj (K.amp p y) ∂Q :=
    (eq10True_observation_angular F x y).symm
  have hb (p x y : PhysicalSpace d) : ‖K.amp p x * conj (K.amp p y)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj, hp, hp, mul_one]
  have hcont (x : PhysicalSpace d) : Continuous (fun p => K.amp p x) :=
    K.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨fun y x => eq10AngularCountKernel F x y, ?_, Q.real univ,
    ENNReal.toReal_nonneg, ?_⟩
  · change Continuous (fun z : PhysicalSpace d × PhysicalSpace d =>
      eq10AngularCountKernel F z.2 z.1)
    simp only [hpl]
    apply MeasureTheory.continuous_of_dominated (bound := fun _ => 1)
    · intro z
      exact ((hcont z.2).mul (Complex.continuous_conj.comp (hcont z.1))).aestronglyMeasurable
    · intro z
      exact Eventually.of_forall fun p => hb p z.2 z.1
    · exact integrable_const _
    · apply Eventually.of_forall
      intro p
      have h2 : Continuous (fun z : PhysicalSpace d × PhysicalSpace d => K.amp p z.2) :=
        K.continuous.comp (continuous_const.prodMk continuous_snd)
      have h1 : Continuous (fun z : PhysicalSpace d × PhysicalSpace d => K.amp p z.1) :=
        K.continuous.comp (continuous_const.prodMk continuous_fst)
      exact h2.mul (Complex.continuous_conj.comp h1)
  · intro y x
    rw [hpl, ← one_mul (Q.real univ)]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun p => hb p x y)

/-- The same whole physical aperture operator GG* is given by the actual
bounded angular kernel, with equality in the original restricted L² space. -/
theorem eq14_actual_angular_spatial_operator_apply {d : ℕ} (F H : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict H)]
    (g : Lp ℂ 2 (volume.restrict H)) :
    (eq14ActualAngularSpatialKernel F).operator (volume.restrict H) (volume.restrict H) g =
      (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F)) (volume.restrict H)
        (((eq10PhysicalSynthesis d).operator
          (volume.restrict (eq10CycleBand F)) (volume.restrict H)).adjoint g) := by
  apply Lp.ext
  exact ((eq14ActualAngularSpatialKernel F).operator_rep (ν := volume.restrict H) g).trans
    (eq10True_spatial_angular_count_action F H g).symm

/-- Exact trace-square on the same original angular aperture eigenbasis,
retaining multiplicity and integrating the true angular amplitude (not the
phase synthesis amplitude, which appears in the trace rather than its square). -/
theorem eq14_actual_physical_spatial_trace_sq {d : ℕ} {I : Type*}
    (F H : Set (PhysicalSpace d)) [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict H)]
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict H))) (ell : I → ℝ)
    (he :
      let G := (eq10PhysicalSynthesis d).operator
        (volume.restrict (eq10CycleBand F)) (volume.restrict H)
      ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) :
    Summable (fun i => ell i ^ 2) ∧
      (∑' i, ell i ^ 2) = ∫ x in H, ∫ y in H, ‖eq10AngularCountKernel F x y‖ ^ 2 := by
  let W := volume.restrict H
  let K := eq14ActualAngularSpatialKernel F
  let : Countable I := eq14_physical_spatial_basis_countable H u
  have hEnergy (i : I) : ‖K.operator W W (u i)‖ ^ 2 = ell i ^ 2 := by
    rw [show K.operator W W (u i) = (ell i : ℂ) • u i from
      (eq14_actual_angular_spatial_operator_apply F H (u i)).trans (he i)]
    rw [norm_smul, u.orthonormal.norm_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨(K.summable_HS_energy (μ := W) (ν := W) u u.orthonormal).congr hEnergy, ?_⟩
  calc
    _ = ∑' i, ‖K.operator W W (u i)‖ ^ 2 := (tsum_congr hEnergy).symm
    _ = ∫ x, ∫ y, ‖K.amp y x‖ ^ 2 ∂W ∂W := eq14_kernel_basis_energy_exact W W K u
    _ = _ := rfl

end C181Broader
