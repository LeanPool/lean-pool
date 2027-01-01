/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ScaledInterior
public import LeanPool.LiYau.Vector.WeightedKernel

/-! # Weighted Li–Yau from a bracket-generating model -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))

theorem weighted_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E] {Y : ι → Field 𝓘(ℝ, E) E}
    (V : ι → Field M Z) (σ : κ → ℕ) (j : ∀ i, 0 < σ i)
    (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (b : BracketRank V 0)
    (h : ∀ x, BracketRank Y x) (v : euclideanCorrection Y = 0)
    (f : ∀ y : Z, ∀ a : ℝ, 0 < a → ∃ φ : E → Z, ScaledMap Y V φ a ∧ φ 0 = y) :
    letI := (d.accessible (realCoordinates κ) j b).metric
    let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧
      ∃ B : ∀ i, Adjoint ν (W i) ((0 : ι → Z → ℝ) i),
        ∃ p δ N, 1 ≤ δ ∧ 0 < N ∧ AllScales W δ N ∧ Estimates B p δ N := by
  have a := d.accessible (realCoordinates κ) j b
  have l := model_interior h v a f
  have r := (hormander ν ι).global (d.global_rank (realCoordinates κ) j b)
  rw [weighted_correction V σ j d b] at r
  have q := d.estimates (realCoordinates κ) j b
  exact ⟨q.1,q.2 r (a.interior l)⟩

theorem weighted_transitive [Nonempty κ] (V : ι → Field M Z) (σ : κ → ℕ)
    (j : ∀ i, 0 < σ i) (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (b : BracketRank V 0)
    (h : ∀ y : Z, ∃ φ : Z → Z, Scales V φ 1 ∧ φ 0 = y) :
    letI := (d.accessible (realCoordinates κ) j b).metric
    let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧
      ∃ B : ∀ i, Adjoint ν (W i) ((0 : ι → Z → ℝ) i),
        ∃ p δ N, 1 ≤ δ ∧ 0 < N ∧ AllScales W δ N ∧ Estimates B p δ N := by
  have c := realCoordinates κ
  refine weighted_model V σ j d b (d.global_rank c j b) (weighted_correction V σ j d b) ?_
  intro y a p
  obtain ⟨φ,k,e⟩ := h y
  let G := linearChange (Homeomorph.refl Z) (anisotropic σ a p)
  have g : Scales V G a := c.scales (d a p)
  refine ⟨φ ∘ G,⟨k.smooth.comp g.smooth,?_⟩,by simp [G,linearChange,e]⟩
  intro i x
  rw [mfderiv_comp _ ((k.smooth _).mdifferentiableAt (by simp))
    ((g.smooth _).mdifferentiableAt (by simp)),ContinuousLinearMap.comp_apply,g.push,
    map_smul,k.push,one_smul]
  rfl

end
end LiYau.VectorForm
