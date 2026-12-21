/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import LeanPool.LiYau.Symbol.Ramp
public import LeanPool.LiYau.CD.Calculus

/-! # Differentiating a localized positive-part potential on a time window -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol.Comparison
open Curvature
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  {J : Set ℝ} {a t r : ℝ} {u : ℝ → X → ℝ} {g : X → ℝ}

theorem potential_time (o : IsOpen J) (c : Smooth I J u) (j : t ∈ J)
    (d : Continuous g) (k : HasCompactSupport g) :
    HasDerivAt (fun s => ∫ x, potential (u s x) * g x ^ 2 ∂μ)
      (∫ x, timeD u t x * (ramp (u t x) * g x ^ 2) ∂μ) t := by
  let F := fun s x => potential (u s x) * g x ^ 2
  let D := fun s x => timeD u s x * (ramp (u s x) * g x ^ 2)
  obtain ⟨δ,p,l⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds j)
  let U := closedBall t δ
  have C (s) (m : s ∈ U) : Continuous (F s) :=
    (potential_cont.comp (c.slice (l m)).continuous).mul (d.pow 2)
  have w : ContinuousOn D.uncurry (U ×ˢ tsupport g) := by
    rintro ⟨s,x⟩ h
    exact ((c.time _ (l h.1) x).continuousAt.mul
      ((ramp_smooth.continuous.continuousAt.comp (c _ (l h.1) x).continuousAt).mul
        ((d.comp continuous_snd).continuousAt.pow 2))).continuousWithinAt
  obtain ⟨M,b⟩ := ((isCompact_closedBall t δ).prod k.isCompact).exists_bound_of_continuousOn w
  have h : U ∈ 𝓝 t := closedBall_mem_nhds t p
  have E : Continuous (D t) := (c.time.slice j).continuous.mul
    ((ramp_smooth.continuous.comp (c.slice j).continuous).mul (d.pow 2))
  have a : HasCompactSupport (fun x => g x ^ 2) := by
    simp_rw [sq]
    exact k.mul_right
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (bound:=(tsupport g).indicator (fun _ => M)) h
    (Eventually.mono h fun s hs => (C s hs).aestronglyMeasurable)
    ((C _ (mem_of_mem_nhds h)).integrable_of_hasCompactSupport a.mul_left)
    E.aestronglyMeasurable (ae_of_all _ fun x s hs => ?_)
    ((integrableOn_const k.isCompact.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport _).measurableSet)
    (ae_of_all _ fun x s hs => ?_)).2
  · by_cases i : x ∈ tsupport g
    · rw [indicator_of_mem i]
      exact b (s,x) ⟨hs,i⟩
    simp [D,i,image_eq_zero_of_notMem_tsupport i]
  have z := ((potential_has _).comp s (timeD_has (c s (l hs) x))).mul_const (g x ^ 2)
  convert z using 1
  · rfl
  · unfold D
    ring

end DiffusionSymbol.Comparison
end
end LiYau
