/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Parts

/-! # Integration against the spacetime formal adjoint -/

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
  [FiniteDimensional ℝ X] [Fintype ι]
local notation "F" => 𝓓_{K}(ℝ × X, ℝ)
local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}
variable [MeasurableSpace X] [BorelSpace X] (μ : Measure (ℝ × X)) [μ.IsAddHaarMeasure]

theorem parts_time (f g : F) :
    dot μ (δ temporal f) g = -dot μ f (δ temporal g) := by
  rw [parts]
  have e : Subelliptic.mul (divergence temporal) g = 0 := by
    ext z
    rw [Subelliptic.mul_apply,divergence_time,zero_mul]
    rfl
  rw [e,map_zero,sub_zero]

theorem test_identity (Y : ι → Field J X) (f g : F) :
    (∫ z, g z * Localizer.adj temporal (spatial Y) (correction Y) f z ∂μ) =
      ∫ z, f z * ((∑ i, second Y i g z) - δ temporal g z) ∂μ := by
  have e : dot μ (δ temporal f + ∑ i, second Y i f) g =
      dot μ f ((∑ i, second Y i g) - δ temporal g) := by
    rw [map_add,LinearMap.add_apply,map_sum,LinearMap.sum_apply,parts_time,map_sub,map_sum,
      sub_eq_add_neg,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [parts_space,Subelliptic.symm f,parts_space,Subelliptic.symm]
  rw [Subelliptic.symm,dot_eq,dot_eq] at e
  have a (v w : F) (z : D) : (v+w) z = v z + w z := rfl
  have b (v w : F) (z : D) : (v-w) z = v z - w z := rfl
  simpa only [a,b,Localizer.test_sum,second,Subelliptic.mul_apply,Localizer.adj] using e

omit [MeasurableSpace X] [BorelSpace X] in
theorem laplace_test (Y : ι → Field J X) (g : F) (z : D) :
    laplace Y (euclideanCorrection Y) (Function.curry g z.1) z.2 = ∑ i, second Y i g z := by
  have h := test_real Y g z
  rw [adjointTest,along_time g.contDiff,Localizer.adj] at h
  exact add_left_cancel h

end
end LiYau.VectorForm.Parabolic
