/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Hypoelliptic
public import LeanPool.LiYau.Vector.RegularHomogeneous
public import LeanPool.LiYau.Vector.SmoothDensity

/-! # Compact Li–Yau from smooth density, the control metric and two local analytic inputs -/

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

namespace SmoothDensity
variable (h : SmoothDensity I μ ν)

/-- The chosen formal-adjoint correction for each horizontal field. -/
def correction (V : ι → Field I X) (i : ι) : X → ℝ :=
  (h.adjoint (V i)).choose

omit [Fintype ι] in
theorem correction_spec (V : ι → Field I X) (i : ι) :
    letI := h.locallyFinite
    CMDiff ∞ (h.correction V i) ∧ Adjoint μ (V i) (h.correction V i) :=
  (h.adjoint (V i)).choose_spec

theorem compact [I.Boundaryless] [CompactSpace X] [Nontrivial X] (e : SubunitDistance V)
    (q : Hypoelliptic μ V (h.correction V)) (l : LocalInterior V (h.correction V)) :
    letI := h.locallyFinite
    let B := fun i => (h.correction_spec V i).2
    ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
      ∃ r : ℝ, IsLeast (form μ V).positiveSpectrum r ∧
        IsGreatest ((h.regular_form V).formRates (dominant (h.adjoints V)) p) r ∧
        IsGreatest (smoothRates V μ p) r := by
  let := h.locallyFinite
  let := h.full
  let B := fun i => (h.correction_spec V i).2
  exact (q.weak_regular B).compact B e l

end SmoothDensity

end VectorForm
end
end LiYau
