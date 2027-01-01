/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartAccess
public import LeanPool.LiYau.Vector.DGReduction
public import LeanPool.LiYau.Vector.SmoothDensity

/-! # The Euclidean correction in volume coordinates -/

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
variable {A : ι → X → ℝ}
namespace DensityChart
variable (h : DensityChart I μ ν e (fun _ => 1))
include h

omit h [MeasurableSpace X] [MeasurableSpace E] [BorelSpace X] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem correction_eq (a : ChartFields V Y e) (j : z ∈ e.target) (i : ι) :
    euclideanCorrection Y i z = negativeDiv e (fun _ => 1) (V i) (e.symm z) := by
  have g : coordinateWord Y (.leaf i) =ᶠ[𝓝 z] flux e (fun _ => 1) (V i) := by
    filter_upwards [e.open_target.mem_nhds j] with y m
    have q := a _ (e.map_target m) i
    rw [e.right_inv m] at q
    rw [flux,one_smul]
    exact q.symm
  rw [negativeDiv,e.right_inv j,div_one,euclideanCorrection]
  unfold divE
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have p : coeff (coordinateWord Y (.leaf i)) l =ᶠ[𝓝 z]
      coeff (flux e (fun _ => 1) (V i)) l := by
    filter_upwards [g] with x hx
    simp [coeff,hx]
  rw [p.fderiv_eq]

variable [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem adjoint_eq (a : ChartFields V Y e) (j : z ∈ e.target)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i)) (i : ι) :
    euclideanCorrection Y i z = A i (e.symm z) := by
  have k : AdjointOn μ (V i) e.source (negativeDiv e (fun _ => 1) (V i)) :=
    ⟨h.negativeDiv_smooth _,fun _ c u s => h.parts _ c u s⟩
  have m : AdjointOn μ (V i) univ (A i) :=
    ⟨fun x _ => (b i).1 x,fun f c u _ => (b i).2.2 _ c u⟩
  rw [correction_eq a j]
  exact k.overlap m e.open_source isOpen_univ ⟨e.map_target j,mem_univ _⟩

end DensityChart
end
end LiYau.VectorForm
