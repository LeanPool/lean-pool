/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Time
public import LeanPool.LiYau.Symbol.Divergence

/-! # Time differentiation commutes with the symbol divergence operator -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
variable (A)
include s
local notation "Y" => VectorForm.horizontal
local notation "ι" => Fin (Module.finrank ℝ E)
variable [I.Boundaryless]
open Curvature

theorem op_time {J : Set ℝ} {u : ℝ → X → ℝ} {t : ℝ}
    (o : IsOpen J) (c : Smooth I J u) (j : t ∈ J) (x : X) :
    HasDerivAt (fun z => A.operator s (u z) x) (A.operator s (timeD u t) x) t := by
  obtain ⟨V,W,B,r⟩ := A.op_mixed s x
  have b := joint o c j x
  rw [r _ (c.time.slice j)]
  let F := fun i z => Y (W i) (Y (V i) (u z)) x - B i x * Y (V i) (u z) x
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun z => ∑ i, F i z)
  · apply HasDerivAt.fun_sum
    intro i _
    have a := (b.diff (V i)).exchange (W i)
    have h : dt (VectorForm.diff (V i) u) t =ᶠ[𝓝 x] Y (V i) (timeD u t) :=
      Eventually.of_forall fun y => ((joint o c j y).exchange (V i)).deriv
    rw [VectorForm.horizontal_congr (W i) h] at a
    exact a.sub ((b.exchange (V i)).const_mul _)
  filter_upwards [o.eventually_mem j] with z hz
  exact r _ (c.slice hz)

end DiffusionSymbol
end
end LiYau
