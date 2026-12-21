/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.VolumeChart
public import LeanPool.LiYau.Vector.ChartDiff
public import LeanPool.LiYau.Vector.UniformRank

/-! # Bracket generation in smooth volume charts -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
local notation "J" => 𝓘(ℝ,E)
variable {ι : Type*} {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ, E) E} {x : X} {z : E}
open VectorField
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)
omit [BorelSpace X] [BorelSpace E] [ν.IsAddHaarMeasure]

/-- Compatibility of the fields with the derivative of the chart on its source. -/
def ChartFields (V : ι → Field I X) (Y : ι → Field J E) (e : OpenPartialHomeomorph X E) :=
  ∀ x ∈ e.source, ∀ i, mfderiv I J e x ((V i).val x) = (Y i).val (e x)

namespace DensityChart
variable (h : DensityChart I μ ν e ρ)
include h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
theorem invertible (i : x ∈ e.source) : (mfderiv I J e x).IsInvertible := by
  let F : PartialDiffeomorph I J X E ∞ :=
    ⟨e.toPartialEquiv,e.open_source,e.open_target,
      fun y j => (h.forward y j).contMDiffWithinAt,
      fun z j => (h.inverse z j).contMDiffWithinAt⟩
  have g : IsLocalDiffeomorphAt I J ∞ e x :=
    PartialDiffeomorph.isLocalDiffeomorphAt I J ∞ F i
  exact g.isInvertible_mfderiv (by simp)

theorem word (a : ChartFields V Y e) (w : Word ι) (i : x ∈ e.source) :
    mpullback I J e (w.eval Y).val x = (w.eval V).val x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  induction w generalizing x with
  | leaf j =>
    rw [mpullback_apply,(h.invertible i).inverse_apply_eq]
    exact (a x i j).symm
  | bracket u w l m =>
    have b : mpullback I J e (u.eval Y).val =ᶠ[𝓝 x] (u.eval V).val :=
      Eventually.mono (e.open_source.mem_nhds i) fun _ j => l j
    have d : mpullback I J e (w.eval Y).val =ᶠ[𝓝 x] (w.eval V).val :=
      Eventually.mono (e.open_source.mem_nhds i) fun _ j => m j
    simp only [Word.eval,lie]
    rw [mpullback_mlieBracket (((u.eval Y).property _).mdifferentiableAt (by simp))
      (((w.eval Y).property _).mdifferentiableAt (by simp)) (h.forward _ i) (by simp)]
    exact b.mlieBracket_vectorField_eq d

theorem rank (a : ChartFields V Y e) (i : x ∈ e.source)
    (b : BracketRank V x) : BracketRank Y (e x) := by
  obtain ⟨w,j⟩ := b
  refine ⟨w,LinearIndependent.of_comp (mfderiv I J e x).inverse.toLinearMap ?_⟩
  change LinearIndependent ℝ (fun k => mpullback I J e ((w k).eval Y).val x)
  simp_rw [h.word a _ i]
  exact j

end DensityChart
end
end LiYau.VectorForm
