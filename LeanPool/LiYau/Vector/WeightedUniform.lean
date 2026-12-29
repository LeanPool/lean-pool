/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeightedCorrection

/-! # Weighted Li–Yau from the uniform Euclidean interior estimate -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {V : ι → Field I X} {W : ι ⊕ β → Field I X} {U : Set X} {x : X}


variable [Fintype ι] [PreconnectedSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [FiniteDimensional ℝ E]

omit [LocallyCompactSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ E] in
theorem Accessible.interior (a : Accessible V) {A : ι → X → ℝ}
    (b : ∀ x, InteriorAt V A x) :
    letI := a.metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    LocalInterior W A := by
  let cyl₀ := travelCylinder V
  let _ := a.metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  change LocalInterior W A
  intro x
  obtain ⟨r,C,p,q,k⟩ := b x
  obtain ⟨T,l,o,i⟩ := _root_.mem_nhds_iff.mp k
  refine ⟨T,r,C,o,i,p,q,fun y j t R g u z => ?_⟩
  have m := l j t R g u z
  have e : cyl t y (2*R) = cyl₀ t y (2*R) := by
    unfold cyl cyl₀ travelCylinder
    congr 1
    ext v
    rw [mem_closedBall,dist_comm]
    rfl
  rw [e]
  exact m

variable {κ : Type*} [Fintype κ]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))

theorem weighted_uniform (V : ι → Field M Z) (σ : κ → ℕ) (j : ∀ i, 0 < σ i)
    (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (b : BracketRank V 0)
    (g : ∀ W : ι ⊕ Fin (Module.finrank ℝ Z) → Field M Z,
      BoundedSystem W → UniformRank W → Accessible W →
        ∀ x, InteriorAt W (euclideanCorrection W) x) :
    letI := (d.accessible (realCoordinates κ) j b).metric
    let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ (Hypoelliptic ν W 0 →
      ∃ B : ∀ i, Adjoint ν (W i) ((0 : ι → Z → ℝ) i),
        ∃ p δ N, 1 ≤ δ ∧ 0 < N ∧ AllScales W δ N ∧ Estimates B p δ N) := by
  have a := d.accessible (realCoordinates κ) j b
  have l := dg_reduce a (d.global_rank (realCoordinates κ) j b) g
  rw [weighted_correction V σ j d b] at l
  have h := d.estimates (realCoordinates κ) j b
  exact ⟨h.1,fun q => h.2 q (a.interior l)⟩

end
end LiYau.VectorForm
