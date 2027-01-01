/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.Barrier
public import LeanPool.LiYau.Regular.Evaluation
public import LeanPool.LiYau.ContinuousPositive
public import LeanPool.LiYau.Form.KernelTime

/-! # Heat kernel existence from local volume doubling and Poincaré -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
open Regularity
include m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P



/-- Lemma `lem:kernel-from-VD-PI`. A single positive range of radii suffices
for an everywhere positive heat kernel at every positive time. -/
theorem kernel_from_VD_PI (hR : 0 < R) :
    ∃ p : ℝ → X → X → ℝ, h.Kernel p ∧
      ContinuousOn (fun q : ℝ × X × X => p q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let E := evaluation h d m (oscillation h d m hc Dbl hC P hR)
  obtain ⟨η,p,b⟩ := small h d m hc Dbl hC P
  have K := E.isKernel (row_nonzero h d m p b hR E)
  exact ⟨E.kernel,K,by simpa using K.point_joint 0⟩

end
end LiYau.FormData.IsDirichlet
