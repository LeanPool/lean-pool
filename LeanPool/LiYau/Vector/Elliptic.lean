/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Regularity
public import LeanPool.LiYau.Vector.CompactEuclidean

/-! # The step-one compact theorem with the DG estimate as sole PDE input -/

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


/-- Full rank of the field family at a point, expressed as spanning the tangent space. -/
def FullRank (V : ι → Field I X) (x : X) :=
  Submodule.span ℝ (range (fun i => (V i).val x)) = ⊤

omit [Fintype ι] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E]
    [BorelSpace E] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem FullRank.bracket (b : FullRank V x) : BracketRank V x := by
  apply bracketRank_iff.mpr
  apply top_unique
  rw [← show Submodule.span ℝ (range (fun i => (V i).val x)) = ⊤ from b]
  exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨.leaf i,rfl⟩)

omit [Fintype ι] [BorelSpace X] [BorelSpace E] [ν.IsAddHaarMeasure]
    [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem DensityChart.spanning {Y : ι → Field 𝓘(ℝ, E) E}
    (h : DensityChart I μ ν e ρ) (a : ChartFields V Y e) (j : x ∈ e.source)
    (b : FullRank V x) : Parabolic.Spanning Y (e x) := by
  intro l m
  let L : TangentSpace I x →ₗ[ℝ] ℝ := l.toLinearMap.comp (mfderiv I 𝓘(ℝ,E) e x).toLinearMap
  have t : ⊤ ≤ LinearMap.ker L := by
    rw [← show Submodule.span ℝ (range (fun i => (V i).val x)) = ⊤ from b]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change l (mfderiv I 𝓘(ℝ,E) e x ((V i).val x)) = 0
    rw [a x j i]
    exact m i
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (h.invertible j).surjective y
  exact t (show z ∈ (⊤ : Submodule ℝ (TangentSpace I x)) from Submodule.mem_top)

theorem SmoothDensity.elliptic [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [Nontrivial E] (h : SmoothDensity I μ ν) {A : ι → X → ℝ}
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (r : ∀ x, FullRank V x) : Hypoelliptic μ V A := by
  apply h.of_charts b
  intro e Y d a T _ w p
  apply Parabolic.regularity p e.open_target
  intro z j
  have k := d.spanning a (e.map_target j) (r _)
  rwa [e.right_inv j] at k

variable [I.Boundaryless] [PreconnectedSpace X]

namespace SmoothDensity
variable [Nontrivial X] (h : SmoothDensity I μ ν)

theorem compact_elliptic [CompactSpace X]
    (b : ∀ x, FullRank V x)
    (g : DG08 (E × (ℝ × ℝ)) (chartFamily E ι)) :
    let A := h.correction V
    letI := h.locallyFinite
    letI := ((h.localFlows V).accessible (fun x => (b x).bracket)).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ LocalInterior W A ∧
      ∃ B : ∀ i, Adjoint μ (W i) (A i),
        ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
          ∃ r : ℝ, IsLeast (form μ W).positiveSpectrum r ∧
            IsGreatest ((dirichlet μ W (adjointsOf B)).formRates (dominant (adjointsOf B)) p) r ∧
            IsGreatest (smoothRates W μ p) r := by
  let _ := h.nontrivial_model
  let _ := h.locallyFinite
  let _ := h.full
  have r := h.elliptic (h.correction_spec V) b
  have c := h.compact_bracket (V := V) (fun x => (b x).bracket) g.input
  exact ⟨c.1,c.2.1,c.2.2 r⟩

end SmoothDensity
end VectorForm
end
end LiYau
