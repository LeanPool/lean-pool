/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182TriadOp.DRE16
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Column -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Function Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace C182TriadOp

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.column_memLp (K : Kernel X Y) (p : X) :
    MemLp (K.amp p) 2 ν :=
  MemLp.of_bound (K.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    K.cap (Eventually.of_forall (K.norm_le p))

/-- The literal aperture Fourier-spin wave as an L² vector. -/
def Kernel.column (K : Kernel X Y) (ν : Measure Y) [IsFiniteMeasure ν] (p : X) : H2 ν :=
  (K.column_memLp p).toLp (K.amp p)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.column_rep (K : Kernel X Y) (p : X) :
    ⇑(K.column ν p) =ᵐ[ν] K.amp p :=
  MemLp.coeFn_toLp (K.column_memLp p)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.column_inner (K : Kernel X Y) (p q : X) :
    ⟪K.column ν p, K.column ν q⟫_ℂ = K.modeKernel ν p q := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.column_rep (ν := ν) p, K.column_rep (ν := ν) q] with y hp hq
  simp [hp,hq,mul_comm]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.column_inner_form (K : Kernel X Y) (p : X) (f : H2 ν) :
    ⟪K.column ν p, f⟫_ℂ = K.flip.form f p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.column_rep (ν := ν) p] with y hp
  simp [hp,Kernel.flip,mul_comm]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.column_dist_sq (K : Kernel X Y) (p q : X) :
    ‖K.column ν p - K.column ν q‖ ^ 2 =
      ∫ y, ‖K.amp p y - K.amp q y‖ ^ 2 ∂ν := by
  rw [energy_L2]
  apply integral_congr_ae
  filter_upwards [K.column_rep (ν := ν) p, K.column_rep (ν := ν) q,
    Lp.coeFn_sub (K.column ν p) (K.column ν q)] with y hp hq hsub
  rw [hsub, Pi.sub_apply, hp, hq]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.continuous_column [FirstCountableTopology X] (K : Kernel X Y) :
    Continuous (K.column ν) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have h : Tendsto (fun p => ∫ y, ‖K.amp p y - K.amp q y‖ ^ 2 ∂ν)
      (𝓝 q) (𝓝 (∫ y, ‖K.amp q y - K.amp q y‖ ^ 2 ∂ν)) :=
    continuousAt_of_dominated (bound := fun _ => (K.cap + K.cap)^2)
      (Eventually.of_forall fun p =>
        (((K.continuous.comp (continuous_const.prodMk continuous_id)).sub
          (K.continuous.comp (continuous_const.prodMk
              continuous_id))).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun p => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (K.norm_le p y) (K.norm_le q y))) 2)
      (integrable_const _)
      (Eventually.of_forall fun y => by
        exact ((((K.continuous.comp (continuous_id.prodMk continuous_const)).sub
          continuous_const).norm.pow 2).continuousAt))
  simp only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero] at h
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, ← K.column_dist_sq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hh

/-- Projection is in the actual aperture space, not a grid on the probe side. -/
def Kernel.projectedModeKernel (K : Kernel X Y) (ν : Measure Y) [IsFiniteMeasure ν]
    (V : Submodule ℂ (H2 ν)) [V.HasOrthogonalProjection] (p q : X) : ℂ :=
  ⟪V.starProjection (K.column ν p), V.starProjection (K.column ν q)⟫_ℂ

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.projectedModeKernel_oneSide (K : Kernel X Y) (V : Submodule ℂ (H2 ν))
    [V.HasOrthogonalProjection] (p q : X) :
    K.projectedModeKernel ν V p q = ⟪V.starProjection (K.column ν p), K.column ν q⟫_ℂ := by
  rw [Kernel.projectedModeKernel, ← V.inner_starProjection_left_eq_right,
    V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem _)]

/-- The projected column Gram is pointwise and represents the actual
operator X†QX on its original tagged measure space. -/
theorem Kernel.projectedModeKernel_operator (K : Kernel X Y) (V : Submodule ℂ (H2 ν))
    [V.HasOrthogonalProjection] (f : H2 μ) :
    ⇑((K.operator μ ν).adjoint (V.starProjection (K.operator μ ν f))) =ᵐ[μ]
      (fun p => ∫ q, K.projectedModeKernel ν V p q * f q ∂μ) := by
  rw [K.operator_adjoint]
  filter_upwards [K.flip.operator_rep (V.starProjection (K.operator μ ν f))] with p hp
  rw [hp, ← K.column_inner_form, ← V.inner_starProjection_left_eq_right,
    ← ContinuousLinearMap.adjoint_inner_left, K.operator_adjoint, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.flip.operator_rep (V.starProjection (K.column ν p))] with q hq
  rw [RCLike.inner_apply', hq, ← K.column_inner_form, ← inner_conj_symm,
    K.projectedModeKernel_oneSide]
  simp only [Complex.conj_conj]

end C182TriadOp
