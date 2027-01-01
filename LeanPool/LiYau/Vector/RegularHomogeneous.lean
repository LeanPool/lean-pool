/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.RegularCompact
public import LeanPool.LiYau.Vector.HomogeneousWeak

/-! # Homogeneous manifold theorem without an assumed heat kernel -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] (B : ∀ i, Adjoint μ (V i) ((0 : ι → X → ℝ) i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
include B
variable [I.Boundaryless]

theorem WeakRegular.homogeneous {o : X} (q : WeakRegular μ V) (e : SubunitDistance V)
    (d : Expands V o) (l : LocalInterior V 0) :
    ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ AllScales V δ M ∧ Estimates B p δ M := by
  let := d.proper e
  obtain ⟨p,K,s⟩ := q.kernel B e
  obtain ⟨δ,M,j,k,g,b,w⟩ := homogeneous_weak B K s e d l
  exact ⟨p,δ,M,j,k,g,q.estimates B K b w⟩

end VectorForm
end
end LiYau
