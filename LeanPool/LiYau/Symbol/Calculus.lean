/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Maximum
public import LeanPool.LiYau.Symbol.LogRule
public import LeanPool.LiYau.Symbol.OpTime

/-! # The generalized curvature-dimension calculus from two smooth symbols -/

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

/-- Only the horizontal symbol enters the divergence operator. -/
def calculus (Z : DiffusionSymbol I X) : Calculus I X where
  L := A.operator s
  G := A.pair
  Z := Z.pair
  L_add := fun c d => A.op_add s c d
  L_scale := fun r {_} c => A.op_scale s r c
  G_add := fun c d i => field_add (A.grad c) d i
  G_scale := fun r {_ _} c d => field_scale (A.grad c) r d
  Z_add := fun c d i => field_add (Z.grad c) d i
  G_nonneg := fun _ => A.pair_nonneg _
  Z_nonneg := fun _ => Z.pair_nonneg _
  log_rule := fun c j => A.op_log s c j
  L_smooth := fun c => A.op_smooth s c
  G_smooth := fun o c => A.pair_smooth o c
  Z_smooth := fun o c => Z.pair_smooth o c
  L_time := fun o c _ j => A.op_time s o c j
  G_time := fun o c _ j => A.pair_time o c j
  Z_time := fun o c _ j => Z.pair_time o c j
  maximum := fun c d _ m => A.maximum s c d m

end DiffusionSymbol
end
end LiYau
