/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import LeanPool.LiYau.Vector.Superposition

/-! # The Volterra integral on a compact time window -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LiYau.VectorForm
noncomputable section
namespace SmoothODE
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]
/-- The closed unit interval of integration parameters. -/
abbrev Window := Icc (-1 : ℝ) 1
/-- The space of continuous paths parameterized by the unit interval. -/
abbrev PathSpace (E : Type*) [TopologicalSpace E] := C(Window,E)
/-- Project a real parameter to the closed unit interval. -/
def clamp : ℝ → Window := projIcc _ _ (by norm_num)

theorem clamp_continuous : Continuous clamp := continuous_projIcc

theorem clamp_eq (s : Window) : clamp s = s := by simp [clamp]

theorem primitive (f : PathSpace E) (b : ℝ) :
    HasDerivAt (fun r => ∫ t in (0:ℝ)..r, f (clamp t)) (f (clamp b)) b := by
  have h : Continuous (fun t => f (clamp t)) := f.continuous.comp clamp_continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- The running integral of a path from zero to the current parameter. -/
def volterra : PathSpace E →L[ℝ] PathSpace E := by
  let op (f : PathSpace E) : PathSpace E :=
    ⟨fun s => ∫ t in (0:ℝ)..(s:ℝ), f (clamp t),
      (continuous_iff_continuousAt.mpr fun b =>
        (primitive f b).continuousAt).comp continuous_subtype_val⟩
  let L : PathSpace E →ₗ[ℝ] PathSpace E :=
    { toFun := op
      map_add' := by
        intro f g
        ext s
        exact intervalIntegral.integral_add
          ((f.continuous.comp clamp_continuous).intervalIntegrable _ _)
          ((g.continuous.comp clamp_continuous).intervalIntegrable _ _)
      map_smul' := by
        intro c f
        ext s
        exact intervalIntegral.integral_smul c (fun t => f (clamp t)) }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  apply ((op f).norm_le (norm_nonneg f)).mpr
  intro s
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => f (clamp t)) (fun t _ => f.norm_coe_le_norm (clamp t))).trans
  rw [sub_zero]
  exact mul_le_of_le_one_right (norm_nonneg f) (abs_le.mpr s.property)

theorem volterra_apply (f : PathSpace E) (s : Window) :
    volterra f s = ∫ t in (0:ℝ)..(s:ℝ), f (clamp t) := rfl

theorem picard_smooth (f : C(E, E)) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun w : PathSpace E => volterra (f.comp w)) :=
  volterra.contDiff.comp (smooth_postcomp f h)

end SmoothODE
end
end LiYau.VectorForm
