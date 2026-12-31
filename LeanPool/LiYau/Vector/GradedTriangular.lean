/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedZero

/-! # Triangularity at arbitrary positive homogeneous order -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
variable {V : ι → Field 𝓘(ℝ, κ → ℝ) (κ → ℝ)} {σ : κ → ℕ}

namespace Graded
variable {m : ℕ} {f : (κ → ℝ) → (κ → ℝ)}

theorem Order.triangular (b : Order σ f m) (j : ∀ i, 0 < σ i)
    (c : ContDiff ℝ ∞ f) (p₁ : 0 < m) : Triangular σ f := by
  intro i x y h
  obtain ⟨C,U,k,l⟩ := ((c.of_le (show 1 ≤ ∞ by simp)).contDiffAt (x:=0)).exists_lipschitzOnWith
  let A (a : ℝ) (x : κ → ℝ) := fun j => a ^ σ j * x j
  have t (x : κ → ℝ) : Tendsto (fun a => A a x) (𝓝[>] 0) (𝓝 0) :=
    coordinate_tendsto (ψ:=Homeomorph.refl (κ → ℝ)) j x
  have g : Tendsto (fun a : ℝ => a * C * dist x y) (𝓝[>] 0) (𝓝 0) := by
    have d : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (d.mul_const (C:ℝ)).mul_const (dist x y)
  apply dist_le_zero.mp
  apply ge_of_tendsto g
  filter_upwards [self_mem_nhdsWithin,(t x).eventually k,(t y).eventually k,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with a p u v q
  have P : 0 < a := p
  have z₁ : dist (A a x) (A a y) ≤ a ^ σ i * dist x y := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro z
    by_cases o : σ z < σ i
    · have equal : A a x z = A a y z := by simp only [A, h z o]
      rw [equal, dist_self]
      positivity
    change dist (a ^ σ z * x z) (a ^ σ z * y z) ≤ _
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < a ^ σ z)]
    exact mul_le_mul (pow_le_pow_of_le_one P.le (le_of_lt q) (le_of_not_gt o))
      (dist_le_pi_dist x y z) (abs_nonneg _) (by positivity)
  have e (x : κ → ℝ) : a ^ σ i * f x i = a^m * f (A a x) i := congrFun (b a P x) i
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a ^ σ i)
  calc
    _ = dist (a ^ σ i * f x i) (a ^ σ i * f y i) := by
      rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < a ^ σ i)]
    _ = a^m * dist (f (A a x) i) (f (A a y) i) := by
      rw [e,e,Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < a^m)]
    _ ≤ a^m * (C * (a ^ σ i * dist x y)) := mul_le_mul_of_nonneg_left
      ((dist_le_pi_dist _ _ i).trans ((l.dist_le_mul _ u _ v).trans
        (mul_le_mul_of_nonneg_left z₁ C.val_nonneg))) (by positivity)
    _ ≤ a * (C * (a ^ σ i * dist x y)) := mul_le_mul_of_nonneg_right
      (pow_le_of_le_one P.le (le_of_lt q) p₁.ne') (by positivity)
    _ = _ := by ring

end Graded

end
end LiYau.VectorForm
