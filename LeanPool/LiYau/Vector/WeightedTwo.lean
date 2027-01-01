/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.TwoAffine

/-! # All-scale Li–Yau for arbitrary weighted systems of weights one and two -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))

theorem weighted_two [Nonempty ι] (V : ι → Field M Z) (σ : κ → ℕ)
    (j : ∀ i, 0 < σ i) (l : ∀ i, σ i ≤ 2)
    (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (b : BracketRank V 0) :
    letI := (d.accessible (realCoordinates κ) j b).metric
    let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧
      ∃ B : ∀ i, Adjoint ν (W i) ((0 : ι → Z → ℝ) i),
        ∃ p δ N, 1 ≤ δ ∧ 0 < N ∧ AllScales W δ N ∧ Estimates B p δ N := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨L,h,n⟩ := d.affine j l
  have r := FreeTwo.homogeneous (ι:=ι)
  have g := r.global_rank (realCoordinates _) FreeTwo.pos FreeTwo.rank
  have v := weighted_correction _ _ FreeTwo.pos r FreeTwo.rank
  exact weighted_model V σ j d b g v (FreeTwo.models h n)

end
end LiYau.VectorForm
