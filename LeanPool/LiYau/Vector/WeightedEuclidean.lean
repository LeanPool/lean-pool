/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeightedFlow

/-! # The weighted theorem on real coordinate space with Lebesgue measure -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "J" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "μ" => (volume : Measure (κ → ℝ))


theorem realCoordinates (κ : Type*) [Fintype κ] :
    VolumeCoordinates 𝓘(ℝ,κ → ℝ) (volume : Measure (κ → ℝ)) volume
      (Homeomorph.refl (κ → ℝ)) :=
  ⟨contMDiff_id,contMDiff_id,Measure.map_id⟩

theorem weighted_euclidean (V : ι → Field J Z) (σ : κ → ℕ) (j : ∀ i, 0 < σ i)
    (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (b : Submodule.span ℝ (range (fun w : Word ι => (w.eval V).val 0)) = ⊤) :
    letI := (d.accessible (realCoordinates κ) j (bracketRank_iff.mpr b)).metric
    let W : ι → Field J Z := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ (Hypoelliptic μ W 0 → LocalInterior W 0 →
      ∃ B : ∀ i, Adjoint μ (W i) ((0 : ι → Z → ℝ) i),
        ∃ p δ M, 1 ≤ δ ∧ 0 < M ∧ AllScales W δ M ∧ Estimates B p δ M) :=
  d.estimates (realCoordinates κ) j (bracketRank_iff.mpr b)

end
end LiYau.VectorForm
