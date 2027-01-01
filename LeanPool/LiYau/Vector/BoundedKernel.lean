/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BoundedProper
public import LeanPool.LiYau.Vector.Fundamental
public import LeanPool.LiYau.Vector.StrongKernel

/-! # A smooth fundamental solution for bounded bracket-generating systems -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
local notation "J" => 𝓘(ℝ,E)
variable {V : ι → Field 𝓘(ℝ, E) E}

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν

theorem euclidean_accessible (ν : Measure E) [ν.IsAddHaarMeasure] [Nontrivial E]
    (b : ∀ x, BracketRank V x) : Accessible V := by
  have h : VolumeCoordinates J ν ν (Homeomorph.refl E) :=
    ⟨contMDiff_id,contMDiff_id,Measure.map_id⟩
  exact (h.density.localFlows V).accessible b

theorem BoundedSystem.kernel (ν : Measure E) [ν.IsAddHaarMeasure]
    (c : BoundedSystem V) (b : ∀ x, BracketRank V x) (a : Accessible V) :
    letI := a.metric
    let W : ι → Field J E := fun i => ⟨(V i).val,(V i).property⟩
    let B : ∀ i, Adjoint ν (W i) (euclideanCorrection V i) := euclideanCorrection_adjoint ν V
    ∃ p, (dirichlet ν W (adjointsOf B)).Kernel p ∧ SmoothKernel J p := by
  have h := (hormander ν ι).global b
  have q := h.weak_regular (euclideanCorrection_adjoint ν V)
  have w := a.subunit
  have g := c.proper a
  let m := a.metric
  let W : ι → Field J E := fun i => ⟨(V i).val,(V i).property⟩
  have B : ∀ i, Adjoint ν (W i) (euclideanCorrection V i) := euclideanCorrection_adjoint ν V
  have u : WeakRegular ν W := q
  have e : SubunitDistance W := w
  have complete (Y : Type _) [MetricSpace Y] [ProperSpace Y] : CompleteSpace Y := by infer_instance
  have := @complete E m g
  obtain ⟨p,K,_⟩ := u.kernel B e
  exact ⟨p,K,u.smooth_kernel B K⟩

end
end LiYau.VectorForm
