/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartEquation
public import LeanPool.LiYau.Vector.DGOrders

/-! # Weighted homogeneous estimates with Euclidean analytic inputs -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι]

omit [BorelSpace E] in
theorem HormanderInput.global {ν : Measure E} (h : HormanderInput ν ι)
    {V : ι → Field 𝓘(ℝ, E) E} (b : ∀ x, BracketRank V x) :
    Hypoelliptic ν V (euclideanCorrection V) := by
  intro T t u p
  obtain ⟨w,m,c⟩ := h V univ isOpen_univ (fun _ _ => b _) T t u p
  exact ⟨w,m.mono fun _ k j => k ⟨j,mem_univ _⟩,c⟩

variable {κ : Type*} [Fintype κ] [Nonempty κ]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))

theorem weighted_euclidean_inputs (V : ι → Field M Z) (σ : κ → ℕ) (j : ∀ i, 0 < σ i)
    (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (b : BracketRank V 0)
    (q : HormanderInput ν ι)
    (g : DG08 (Z × (ℝ × ℝ)) (paddedFamily Z ι)) :
    letI := (d.accessible (realCoordinates κ) j b).metric
    let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧
      ∃ B : ∀ i, Adjoint ν (W i) ((0 : ι → Z → ℝ) i),
        ∃ p δ N, 1 ≤ δ ∧ 0 < N ∧ AllScales W δ N ∧ Estimates B p δ N := by
  have r := q.global (d.global_rank (realCoordinates κ) j b)
  rw [weighted_correction V σ j d b] at r
  have h := weighted_dg V σ j d b g.input
  exact ⟨h.1,h.2 r⟩

end
end LiYau.VectorForm
