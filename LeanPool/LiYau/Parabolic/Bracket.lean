/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Interior
public import LeanPool.LiYau.Parabolic.Test
public import LeanPool.LiYau.Vector.LiftRank

/-! # Spatial bracket rank and the space-time frame -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X} {K : TopologicalSpace.Compacts (ℝ × X)}
  [FiniteDimensional ℝ X]

/-- A spatial field lifted to the space-time product. -/
def spatial (Y : ι → Field J X) (j : ι) : VF (D) := ⟨space (Y j),space_smooth _⟩
/-- The constant time-direction field on the space-time product. -/
def temporal : VF (D) := ⟨time,contDiff_const⟩

theorem spatial_word (Y : ι → Field J X) (w : Word ι) (z : D) :
    (word (spatial Y) w).val z = (0,coordinateWord Y w z.2) := by
  have g (a : Word ι) : Differentiable ℝ (coordinateWord Y a) :=
    (contMDiff_vectorSpace_iff_contDiff.mp (a.eval Y).property).differentiable (by simp)
  induction w generalizing z with
  | leaf i => rfl
  | bracket u w i j =>
    have t (v : Word ι) := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).prodMk
      ((g v z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ)))
    simp only [Function.comp_def] at t
    rw [word,coordinate_bracket]
    simp only [bracket,VectorField.lieBracket,funext i,funext j,(t u).fderiv,(t w).fderiv]
    simp

theorem rank (s : ∀ z ∈ K, BracketRank Y z.2) : Rank temporal (spatial Y) K := by
  intro z i l h
  by_contra! a
  have b (v : Option (Word ι)) : l ((frame temporal (spatial Y) v).val z) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (a v) (sq_nonneg _))
  have c : l (1,0) = 0 := b none
  let m := (l.comp (ContinuousLinearMap.inr ℝ ℝ X)).toLinearMap
  have j : Submodule.span ℝ (range (fun v => coordinateWord Y v z.2)) = ⊤ :=
    bracketRank_iff.mp (s z i)
  have t : ⊤ ≤ LinearMap.ker m := by
    rw [← j,Submodule.span_le]
    rintro _ ⟨v,rfl⟩
    change l (0,coordinateWord Y v z.2) = 0
    rw [← spatial_word]
    exact b (some v)
  have e : l = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have d : l (0,x.2) = 0 := t (show x.2 ∈ (⊤ : Submodule ℝ X) from Submodule.mem_top)
    have r : x = x.1 • ((1,0) : D) + (0,x.2) := by simp
    rw [r,map_add,map_smul,c,d]
    simp
  simp [e] at h

end
end LiYau.VectorForm.Parabolic
