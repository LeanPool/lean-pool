/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.DGReduction
public import LeanPool.LiYau.Vector.WeightedEuclidean

/-! # The Euclidean correction in the weighted homogeneous theorem -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "J" => 𝓘(ℝ,E)
variable {V : ι → Field 𝓘(ℝ, E) E} {K : Set E}

theorem euclideanCorrection_smooth (V : ι → Field J E) (i : ι) :
    ContDiff ℝ ∞ (euclideanCorrection V i) := by
  have c : ContDiff ℝ ∞ (coordinateWord V (.leaf i)) :=
    contMDiff_vectorSpace_iff_contDiff.mp (V i).property
  exact contDiff_iff_contDiffAt.mpr fun x => (divE_smooth (c.contDiffAt (x:=x))).neg

theorem euclideanCorrection_adjoint [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] (V : ι → Field J E) (i : ι) :
    Adjoint ν (V i) (euclideanCorrection V i) := by
  refine ⟨(euclideanCorrection_smooth V i).continuous,fun f c k => ?_⟩
  have g : ContDiff ℝ ∞ (coordinateWord V (.leaf i)) :=
    contMDiff_vectorSpace_iff_contDiff.mp (V i).property
  have e (x) : horizontal (V i) f x = fderiv ℝ f x (coordinateWord V (.leaf i) x) := by
    rw [horizontal,mvfderiv_eq_fderiv]
    rfl
  simp only [e,euclideanCorrection,neg_mul,integral_neg]
  exact divE_integral ν k c.contDiff (fun _ _ => g.contDiffAt)

variable {κ : Type*} [Fintype κ] [Fintype ι]
local notation "Z" => (κ → ℝ)
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))

omit [Fintype ι] in
theorem weighted_correction [Finite ι] (V : ι → Field M Z) (σ : κ → ℕ) (j : ∀ i, 0 < σ i)
    (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (b : BracketRank V 0) : euclideanCorrection V = 0 := by
  let _ := Fintype.ofFinite ι
  have e := (d.accessible (realCoordinates κ) j b).subunit
  have h := euclideanCorrection_adjoint ν V
  have m (i : ι) := (euclideanCorrection_smooth V i).contMDiff
  funext i
  let _ := (d.accessible (realCoordinates κ) j b).metric
  let W : ι → Field M Z := fun i => ⟨(V i).val,(V i).property⟩
  have C : VolumeCoordinates M ν ν (Homeomorph.refl Z) :=
    ⟨contMDiff_id,contMDiff_id,Measure.map_id⟩
  have D : DegreeOne W (Homeomorph.refl Z) (anisotropic σ) := d
  exact (D.dilations C).vanish e i (m i) (h i)

end
end LiYau.VectorForm
