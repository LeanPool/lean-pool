/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DilationTests

/-! # Homogeneous estimates from linear dilations in global volume coordinates -/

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
variable {ψ : X ≃ₜ E}

variable {L : (a : ℝ) → 0 < a → E ≃L[ℝ] E}

/-- The degree-one condition in the scalar test form of prop:homogeneous-LY. -/
def DegreeOne (V : ι → Field I X) (ψ : X ≃ₜ E) (L : (a : ℝ) → 0 < a → E ≃L[ℝ] E) :=
  ∀ a : ℝ, ∀ h : 0 < a, ∀ i, ∀ f : X → ℝ, CMDiff ∞ f → ∀ x,
    horizontal (V i) (f ∘ linearChange ψ (L a h)) x =
      a * horizontal (V i) f (linearChange ψ (L a h) x)

omit [Fintype ι] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem DegreeOne.dilations (q : DegreeOne V ψ L) (c : VolumeCoordinates I μ ν ψ) :
    Dilations μ V (ψ.symm 0) := by
  intro a p
  let R := L a p
  refine ⟨linearChange ψ R,c.scales (q a p),?_,?_,c.jacobian R⟩
  · exact c.inverse.comp (R.symm.contDiff.contMDiff.comp c.forward)
  simp [linearChange]

theorem DegreeOne.zero (q : DegreeOne V ψ L) (c : VolumeCoordinates I μ ν ψ)
    (e : SubunitDistance V) (i : ι) :
    letI := c.density.locallyFinite
    Adjoint μ (V i) ((0 : ι → X → ℝ) i) := by
  let := c.density.locallyFinite
  let := c.density.full
  obtain ⟨ρ,g,b⟩ := c.density.adjoint (V i)
  rw [(q.dilations c).vanish e i g b] at b
  exact b

theorem DegreeOne.homogeneous [I.Boundaryless] (q : DegreeOne V ψ L)
    (c : VolumeCoordinates I μ ν ψ) (e : SubunitDistance V)
    (r : Hypoelliptic μ V 0) (l : LocalInterior V 0) :
    letI := c.density.locallyFinite
    ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ AllScales V δ M ∧ Estimates (q.zero c e) p δ M := by
  let := c.density.locallyFinite
  let := c.density.full
  exact (r.weak_regular (q.zero c e)).homogeneous (q.zero c e) e (q.dilations c).expands l

end VectorForm
end
end LiYau
