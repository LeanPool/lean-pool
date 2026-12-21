/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BracketRegular

/-! # The heat kernel for a weighted homogeneous system without interior estimates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι]

variable {κ : Type*} [Fintype κ]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))

theorem weighted_kernel (V : ι → Field M Z) (σ : κ → ℕ) (j : ∀ i, 0 < σ i)
    (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (b : BracketRank V 0) :
    letI m := (d.accessible (realCoordinates κ) j b).metric
    let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ @ProperSpace Z m.toPseudoMetricSpace ∧ WeakRegular ν W ∧
      ∃ B : ∀ i, Adjoint ν (W i) ((0 : ι → Z → ℝ) i),
        ∃ p, (dirichlet ν W (adjointsOf B)).Kernel p ∧ SmoothRows M p := by
  have r := (hormander ν ι).global (d.global_rank (realCoordinates κ) j b)
  rw [weighted_correction V σ j d b] at r
  have a := d.accessible (realCoordinates κ) j b
  have c := realCoordinates κ
  have f := c.forward
  have g := c.inverse
  have v := c.volume
  have e := a.subunit
  let m := a.metric
  let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
  have w : SubunitDistance W := e
  have q : DegreeOne W (Homeomorph.refl Z) (anisotropic σ) := d
  have t : Hypoelliptic ν W 0 := r
  have C : VolumeCoordinates M ν ν (Homeomorph.refl Z) := ⟨f,g,v⟩
  have P := (q.dilations C).expands.proper w
  have h := q.zero C w
  have u := t.weak_regular h
  have complete (Y : Type _) [MetricSpace Y] [ProperSpace Y] : CompleteSpace Y := by infer_instance
  have := @complete Z m P
  exact ⟨w,P,u,h,u.kernel h w⟩

end
end LiYau.VectorForm
