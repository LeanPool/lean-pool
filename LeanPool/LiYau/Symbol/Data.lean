/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.CDEstimate
public import LeanPool.LiYau.Symbol.Curvature

/-! # Bounds for the heat evolution of compact data and its time derivative -/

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
variable {A} [BorelSpace X] [IsLocallyFiniteMeasure μ]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s
open Curvature
variable {p : ℝ → X → X → ℝ} (K : (A.dirichlet s).Kernel p) {t : ℝ}
include K
variable [I.Boundaryless] {Z : DiffusionSymbol I X}

omit K [IsLocallyFiniteMeasure μ] [I.Boundaryless] in
theorem op_compact (A : DiffusionSymbol I X) (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    HasCompactSupport (A.operator s f) := by
  apply HasCompactSupport.of_support_subset_isCompact k.isCompact
  intro x i
  by_contra b
  apply i
  rw [A.op_congr s c (contMDiff_const (c:=(0:ℝ))) (notMem_tsupport_iff_eventuallyEq.mp b),
    Comparison.op_const]
  rfl

omit [I.Boundaryless] in
theorem data_bound (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    ∃ B : ℝ, ∀ t > 0, ∀ x, |evolve μ p f t x| ≤ B ∧ |timeD (evolve μ p f) t x| ≤ B := by
  have := s.full
  have d := (A.op_smooth s c).continuous
  have j := A.op_compact s c k
  obtain ⟨M,h⟩ := k.exists_bound_of_continuous c.continuous
  obtain ⟨N,l⟩ := j.exists_bound_of_continuous d
  refine ⟨max M N,fun t ht x => ?_⟩
  rw [evolve_time s K c k ht]
  exact ⟨(K.pair_bound (c.continuous.memLp_of_hasCompactSupport k) h ht x).trans (le_max_left _ _),
    (K.pair_bound (d.memLp_of_hasCompactSupport j) l ht x).trans (le_max_right _ _)⟩

omit K s [I.Boundaryless] [IsLocallyFiniteMeasure μ] [FiniteDimensional ℝ E]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem shift_energy (A : DiffusionSymbol I X) (c : CMDiff ∞ f) (ε : ℝ) (x : X) :
    A.pair (fun y => f y + ε) (fun y => f y + ε) x = A.pair f f x := by
  rw [A.pair_translate c,A.pair_comm,A.pair_translate c]

end DiffusionSymbol
end
end LiYau
