/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Hormander

/-! # Spatial and temporal adjoints in spacetime -/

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

omit [Fintype ι] in
theorem divergence_space (Y : ι → Field J X) (i : ι) (z : D) :
    (divergence (spatial Y i)).val z = -(correction Y i).val z := by
  let V : X → X := fun x => (Y i).val x
  have c : ContDiff ℝ ∞ V := contMDiff_vectorSpace_iff_contDiff.mp (Y i).property
  have d := c.differentiable (by simp) z.2
  have g : HasFDerivAt (space (Y i))
      ((0 : ℝ →L[ℝ] ℝ).prodMap (fderiv ℝ V z.2)) z :=
    (hasFDerivAt_const _ _).prodMk (d.hasFDerivAt.comp z hasFDerivAt_snd)
  change divE (space (Y i)) z = - -divE V z.2
  rw [neg_neg,divE_trace g.differentiableAt,divE_trace d,g.fderiv]
  change LinearMap.trace ℝ (ℝ × X) ((0 : ℝ →ₗ[ℝ] ℝ).prodMap
    (fderiv ℝ V z.2).toLinearMap) = _
  rw [LinearMap.trace_prodMap',map_zero,zero_add]

theorem divergence_time (z : D) : (divergence temporal).val z = 0 := by
  change divE time z = _
  unfold time
  rw [divE_trace (differentiableAt_const _)]
  simp

/-- One corrected second spatial derivative in the weak parabolic operator. -/
def second (Y : ι → Field J X) (i : ι) (f : F) : F :=
  δ (spatial Y i) (δ (spatial Y i) f) - Subelliptic.mul (correction Y i) (δ (spatial Y i) f)

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure (ℝ × X)) [μ.IsAddHaarMeasure]
omit [Fintype ι] in
theorem parts_space (Y : ι → Field J X) (i : ι) (f g : F) :
    dot μ (second Y i f) g = -dot μ (δ (spatial Y i) f) (δ (spatial Y i) g) := by
  rw [second,map_sub,LinearMap.sub_apply,parts]
  have e : dot μ (δ (spatial Y i) f) (Subelliptic.mul (divergence (spatial Y i)) g) =
      -dot μ (Subelliptic.mul (correction Y i) (δ (spatial Y i) f)) g := by
    rw [dot_eq,dot_eq,← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    rw [Subelliptic.mul_apply,Subelliptic.mul_apply,divergence_space]
    ring
  rw [e]
  ring

end
end LiYau.VectorForm.Parabolic
