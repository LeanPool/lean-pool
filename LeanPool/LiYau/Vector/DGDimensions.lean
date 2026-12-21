/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.LiftInterior
public import LeanPool.LiYau.Vector.WeightedUniform

/-! # Reduction to the Euclidean DG theorem in dimension at least three -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E F ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → Field 𝓘(ℝ, E) E} {D : β → F}
local notation "J" => 𝓘(ℝ,E)
local notation "P" => 𝓘(ℝ,E × F)
variable [Fintype ι]

/-- The order zero and order one interior bounds in the DG appendix. Only
the dimension range of Danielli–Garofalo, Theorem 1.1, is requested. -/
def DGInput (E α : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype α] :=
  3 ≤ Module.finrank ℝ E → ∀ W : α → Field 𝓘(ℝ,E) E,
    BoundedSystem W → UniformRank W → Accessible W →
      ∀ x, InteriorAt W (euclideanCorrection W) x

/-- The padded index type for the lifted Euclidean field system and its added coordinates. -/
abbrev paddedFamily (E ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (ι ⊕ Fin (Module.finrank ℝ (ℝ × ℝ))) ⊕ Fin (Module.finrank ℝ (E × (ℝ × ℝ)))

theorem dg_dimensions [Nontrivial E] (a : Accessible V) (b : ∀ x, BracketRank V x)
    (g : DGInput (E × (ℝ × ℝ)) (paddedFamily E ι)) :
    ∀ x, InteriorAt V (euclideanCorrection V) x := by
  let D := Module.finBasis ℝ (ℝ × ℝ)
  have l := a.lift D.span_eq
  have h : ∀ z, BracketRank (liftSystem V D) z := fun z => (b z.1).lift z.2 D.span_eq
  have m : 3 ≤ Module.finrank ℝ (E × (ℝ × ℝ)) := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self]
    have := Module.finrank_pos (R:=ℝ) (M:=E)
    omega
  intro x
  exact interior_project l (dg_reduce l h (g m) (x,0))

variable {κ : Type*} [Fintype κ] [Nonempty κ]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))

theorem weighted_dg (V : ι → Field M Z) (σ : κ → ℕ) (j : ∀ i, 0 < σ i)
    (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (b : BracketRank V 0)
    (g : DGInput (Z × (ℝ × ℝ)) (paddedFamily Z ι)) :
    letI := (d.accessible (realCoordinates κ) j b).metric
    let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧ (Hypoelliptic ν W 0 →
      ∃ B : ∀ i, Adjoint ν (W i) ((0 : ι → Z → ℝ) i),
        ∃ p δ N, 1 ≤ δ ∧ 0 < N ∧ AllScales W δ N ∧ Estimates B p δ N) := by
  have a := d.accessible (realCoordinates κ) j b
  have l := dg_dimensions a (d.global_rank (realCoordinates κ) j b) g
  rw [weighted_correction V σ j d b] at l
  have h := d.estimates (realCoordinates κ) j b
  exact ⟨h.1,fun q => h.2 q (a.interior l)⟩

end
end LiYau.VectorForm
