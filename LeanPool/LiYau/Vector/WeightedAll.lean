/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedMaps

/-! # All-scale Li–Yau for homogeneous Hörmander systems of arbitrary positive weights -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))

/-- Exponential coordinates on the finite span of bracket fields provide
one model at all centers. Only the original rank test at zero is needed. -/
theorem weighted_all [Nonempty κ] (V : ι → Field M Z) (σ : κ → ℕ)
    (j : ∀ i, 0 < σ i)
    (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (r : BracketRank V 0) :
    letI := (d.accessible (realCoordinates κ) j r).metric
    let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧
      ∃ B : ∀ i, Adjoint ν (W i) ((0 : ι → Z → ℝ) i),
        ∃ p δ N, 1 ≤ δ ∧ 0 < N ∧ AllScales W δ N ∧ Estimates B p δ N := by
  obtain ⟨S,h,b⟩ := Graded.basis d j
  let _ := h.fintype
  let _ := b.nonempty r
  have l (i : S) : 0 < Graded.degrees (fun u : S => u.val) i := Graded.length_pos _
  have g := b.degree d
  have k := b.rank d j
  exact weighted_model V σ j d r (g.global_rank (realCoordinates S) l k)
    (weighted_correction b.model _ l g k) (b.maps d j)

end
end LiYau.VectorForm
