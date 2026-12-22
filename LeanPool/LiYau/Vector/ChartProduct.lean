/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartMeasure

/-! # Measure preservation in local space-time coordinates -/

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
variable [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ]
local notation "τ" => (volume : Measure ℝ)
local notation "Ω" => (Measure.prod τ μ)
local notation "Λ" => (Measure.prod τ ν)
local notation "S₀" => (Set.prod (univ : Set ℝ) e.source)
local notation "T₀" => (Set.prod (univ : Set ℝ) e.target)

open scoped Classical in
/-- Transform the spatial coordinate by the inverse chart and keep time fixed. -/
def chartBack (e : OpenPartialHomeomorph X E) :=
  Prod.map (id : ℝ → ℝ) (e.target.piecewise e.symm (fun _ => e.symm 0))

open scoped Classical in
/-- Transform the spatial coordinate by the forward chart and keep time fixed. -/
def chartFwd (e : OpenPartialHomeomorph X E) :=
  Prod.map (id : ℝ → ℝ) (e.source.piecewise e (fun _ => (0:E)))

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace E] [BorelSpace E] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem chartBack_eq {z : ℝ × E} (j : z.2 ∈ e.target) :
    chartBack e z = (z.1,e.symm z.2) := by rcases z with ⟨_,_⟩; simp [chartBack,j]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace E] [BorelSpace E] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem chartFwd_eq {z : ℝ × X} (j : z.2 ∈ e.source) :
    chartFwd e z = (z.1,e z.2) := by rcases z with ⟨_,_⟩; simp [chartFwd,j]

namespace DensityChart
variable (h : DensityChart I μ ν e (fun _ => 1))
include h

theorem chart_back : MeasurePreserving (chartBack e) ((Λ).restrict T₀) ((Ω).restrict S₀) := by
  classical
  let _ := FiniteDimensional.proper ℝ E
  let G := e.target.piecewise e.symm (fun _ => e.symm 0)
  have g : Measurable G := e.symm.continuousOn.measurable_piecewise
    continuousOn_const e.open_target.measurableSet
  have a : MeasurePreserving G (ν.restrict e.target) (μ.restrict e.source) := by
    refine ⟨g,?_⟩
    ext U u
    rw [Measure.map_apply g u,Measure.restrict_apply u,Measure.restrict_apply (g u)]
    symm
    apply h.measure (u.inter e.open_source.measurableSet)
      ((g u).inter e.open_target.measurableSet) inter_subset_right inter_subset_right
    · intro x i
      exact ⟨by simpa [G,e.map_source i.2,e.left_inv i.2] using i.1,e.map_source i.2⟩
    intro z j
    have l : G z ∈ U := j.1
    exact ⟨by simpa [G,j.2] using l,e.map_target j.2⟩
  simpa only [Measure.prod_restrict] using!
    (MeasurePreserving.id ((τ).restrict univ)).prod a

theorem chart_fwd : MeasurePreserving (chartFwd e) ((Ω).restrict S₀) ((Λ).restrict T₀) := by
  classical
  let _ := FiniteDimensional.proper ℝ E
  let G := e.source.piecewise e (fun _ => (0:E))
  have g : Measurable G := e.continuousOn.measurable_piecewise
    continuousOn_const e.open_source.measurableSet
  have a : MeasurePreserving G (μ.restrict e.source) (ν.restrict e.target) := by
    refine ⟨g,?_⟩
    ext U u
    rw [Measure.map_apply g u,Measure.restrict_apply u,Measure.restrict_apply (g u)]
    apply h.measure ((g u).inter e.open_source.measurableSet)
      (u.inter e.open_target.measurableSet) inter_subset_right inter_subset_right
    · intro x i
      have l : G x ∈ U := i.1
      exact ⟨by simpa [G,i.2] using l,e.map_source i.2⟩
    intro z j
    exact ⟨by simpa [G,e.map_target j.2,e.right_inv j.2] using j.1,e.map_target j.2⟩
  simpa only [Measure.prod_restrict] using!
    (MeasurePreserving.id ((τ).restrict univ)).prod a

end DensityChart
end
end LiYau.VectorForm
