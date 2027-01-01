/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BracketAccessible
public import LeanPool.LiYau.Vector.ManifoldTheorem

/-! # Constructing the compact control metric and kernel from bracket rank and local inputs -/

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
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
variable [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X]

variable [I.Boundaryless] [PreconnectedSpace X]

theorem LocalFlows.intrinsic (f : LocalFlows V) (b : ∀ x, BracketRank V x) :
    letI := (f.accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ ∀ h : SmoothDensity I μ ν,
      letI := h.locallyFinite
      ∃ d : (h.regular_form W).EnergyDominant, (h.regular_form W).Intrinsic d ∧
        (∀ g : X → ℝ, (h.regular_form W).Admissible d g ↔ LipschitzWith 1 g) ∧
        ∀ g : X → ℝ, CMDiff ∞ g →
          (h.regular_form W).localGamma d g =ᵐ[μ] horizontalPair W g g := by
  have e := f.subunit b
  let _ := (f.accessible b).metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  have w : SubunitDistance W := e
  exact ⟨w,fun h => h.intrinsic w⟩

theorem LocalFlows.compact [CompactSpace X] [Nontrivial X] (f : LocalFlows V)
    (b : ∀ x, BracketRank V x) :
    letI := (f.accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    ∀ h : SmoothDensity I μ ν, Hypoelliptic μ W (h.correction W) →
      LocalInterior W (h.correction W) →
      letI := h.locallyFinite
      let B := fun i => (h.correction_spec W i).2
      ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
        ∃ r : ℝ, IsLeast (form μ W).positiveSpectrum r ∧
          IsGreatest ((h.regular_form W).formRates (dominant (h.adjoints W)) p) r ∧
          IsGreatest (smoothRates W μ p) r := by
  have e := f.subunit b
  let _ := (f.accessible b).metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  have w : SubunitDistance W := e
  exact fun h => h.compact w

end VectorForm
end
end LiYau
