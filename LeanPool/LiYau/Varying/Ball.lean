/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Projection

/-! # Uniform inclusion in the target control ball for local scaled maps -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {V : ι → VectorForm.Field 𝓘(ℝ, E) E} {W : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → F} {a s t r : ℝ} {x : E} {u : ℝ → F → ℝ}
local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "S" => 𝓘(ℝ,ℝ)

variable {U : Set E} {A : ι → E → ℝ} {B : ι → F → ℝ}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] {G : Set P} {Y : P → ι → VectorForm.Field 𝓘(ℝ, E) E}
variable (k : IsCompact G) (c : ∀ i, ContDiff ℝ ∞ (fun z : P × E => ((Y z.1 i).val z.2 : E)))
  (b : ∀ α ∈ G, BracketRank (Y α) x)
include k c b

theorem ball_image (W : ι → VectorForm.Field L F) (m : U ∈ 𝓝 x) :
    ∃ D ∈ 𝓝 x, D ⊆ U ∧ ∀ α ∈ G, ∀ φ : E → F, ∀ a > 0, Zoom (Y α) W φ a U →
      ∀ y ∈ D, duration W (φ x) (φ y) ≤ 2*a := by
  obtain ⟨r,p,l⟩ := Metric.mem_nhds_iff.mp m
  let χ : ContDiffBump x := ⟨r/2,r,half_pos p,half_lt_self p⟩
  let Z (α : P) (i : ι) : VectorForm.Field J E :=
    ⟨fun y => χ y • (Y α i).val y,χ.contDiff.contMDiff.smul_section (Y α i).property⟩
  have g (i : ι) : ContDiff ℝ ∞ (fun z : P × E => ((Z z.1 i).val z.2 : E)) :=
    (χ.contDiff.comp contDiff_snd).smul (c i)
  have f (α) (hα : α ∈ G) : BracketRank (Z α) x := by
    refine (b α hα).locality id (fun i => ?_)
    filter_upwards [closedBall_mem_nhds x (half_pos p)] with y h
    change (Y α i).val y = χ y • (Y α i).val y
    rw [χ.one_of_mem_closedBall h,one_smul]
  obtain ⟨D,n,H⟩ := chow g k f (by norm_num : (0:ℝ) < 2)
  refine ⟨D ∩ U,inter_mem n m,inter_subset_right,fun α hα φ a j d y hy => ?_⟩
  obtain ⟨s,v,t⟩ := H α hα y hy.1
  have q (i) (z : E) : mfderiv J L φ z ((Z α i).val z) = a • χ z • (W i).val (φ z) := by
    change mfderiv J L φ z (χ z • (Y α i).val z) = _
    rw [map_smul]
    by_cases w : z ∈ ball x r
    · rw [d.push i z (l w),smul_comm]
    rw [mem_ball,not_lt] at w
    rw [χ.zero_of_le_dist w,zero_smul,zero_smul,smul_zero]
  have z := project d.smooth j (fun y => (abs_of_nonneg (χ.nonneg' y)).le.trans χ.le_one) q t
  exact z.lower.trans (by nlinarith)
end
end LiYau.Varying
