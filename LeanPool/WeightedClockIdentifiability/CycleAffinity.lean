/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! DRE9 (9.7): return clocks and source-row weights cancel on closed cycles.
The permutation representation also allows a disjoint union of cycles.
This file proves actual logarithmic affinities, not only a positive product.
It assumes the rate/precision relation explicitly; deriving it from stationary
observations is a separate proof objective. -/

@[expose] public section

namespace CXS6106n.CycleAffinity
noncomputable section

variable {ι V : Type*} [Fintype ι]

/-- The sum of log forward-to-reverse rate ratios around a cycle. -/
def affinity (v : ι → V) (σ : Equiv.Perm ι) (k : V → V → ℝ) : ℝ :=
  ∑ i, Real.log (k (v i) (v (σ i)) / k (v (σ i)) (v i))

theorem clock_product (v : ι → V) (σ : Equiv.Perm ι) (z : V → ℝ)
    (hz : ∀ i, z (v i) ≠ 0) :
    (∏ i, z (v (σ i)) / z (v i)) = 1 := by
  rw [Finset.prod_div_distrib, Fintype.prod_equiv σ (fun i => z (v (σ i)))
    (fun i => z (v i)) (fun _ => rfl)]
  exact div_self (Finset.prod_ne_zero_iff.mpr (fun i _ => hz i))

theorem clock_scaled_product (v : ι → V) (σ : Equiv.Perm ι)
    (k : V → V → ℝ) (z : V → ℝ) (hz : ∀ i, z (v i) ≠ 0) :
    (∏ i, (k (v i) (v (σ i)) / z (v i)) /
      (k (v (σ i)) (v i) / z (v (σ i)))) =
    ∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i) := by
  have hp : ∀ i, (k (v i) (v (σ i)) / z (v i)) /
      (k (v (σ i)) (v i) / z (v (σ i))) =
      (k (v i) (v (σ i)) / k (v (σ i)) (v i)) *
      (z (v (σ i)) / z (v i)) := by
    intro i
    simp only [div_div_eq_mul_div, div_mul_div_comm]
    ring
  simp_rw [hp]
  rw [Finset.prod_mul_distrib, clock_product v σ z hz, mul_one]

theorem precision_cycle_product (v : ι → V) (σ : Equiv.Perm ι)
    (k K : V → V → ℝ) (z : V → ℝ) (hz : ∀ i, z (v i) ≠ 0)
    (hforward : ∀ i, k (v i) (v (σ i)) = -K (v (σ i)) (v i) / z (v i))
    (hreverse : ∀ i, k (v (σ i)) (v i) = -K (v i) (v (σ i)) / z (v (σ i))) :
    (∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i)) =
      ∏ i, K (v (σ i)) (v i) / K (v i) (v (σ i)) := by
  simp_rw [hforward, hreverse]
  rw [clock_scaled_product v σ (fun i j => -K j i) z hz]
  simp

theorem affinity_eq_log_product (v : ι → V) (σ : Equiv.Perm ι)
    (k : V → V → ℝ)
    (hf : ∀ i, 0 < k (v i) (v (σ i)))
    (hr : ∀ i, 0 < k (v (σ i)) (v i)) :
    affinity v σ k = Real.log (∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i)) := by
  unfold affinity
  exact (Real.log_prod (fun i _ => ne_of_gt (div_pos (hf i) (hr i)))).symm

theorem precision_affinity (v : ι → V) (σ : Equiv.Perm ι)
    (k K : V → V → ℝ) (z : V → ℝ) (hz : ∀ i, z (v i) ≠ 0)
    (hf : ∀ i, 0 < k (v i) (v (σ i)))
    (hr : ∀ i, 0 < k (v (σ i)) (v i))
    (hforward : ∀ i, k (v i) (v (σ i)) = -K (v (σ i)) (v i) / z (v i))
    (hreverse : ∀ i, k (v (σ i)) (v i) = -K (v i) (v (σ i)) / z (v (σ i))) :
    affinity v σ k = Real.log (∏ i, K (v (σ i)) (v i) / K (v i) (v (σ i))) := by
  rw [affinity_eq_log_product v σ k hf hr, precision_cycle_product v σ k K z hz hforward hreverse]

theorem row_scaling_preserves_affinity (v : ι → V) (σ : Equiv.Perm ι)
    (k : V → V → ℝ) (W : V → ℝ)
    (hW : ∀ i, 0 < W (v i))
    (hf : ∀ i, 0 < k (v i) (v (σ i)))
    (hr : ∀ i, 0 < k (v (σ i)) (v i)) :
    affinity v σ (fun i j => k i j / W i) = affinity v σ k := by
  rw [affinity_eq_log_product v σ _ (fun i => div_pos (hf i) (hW i))
    (fun i => div_pos (hr i) (hW (σ i))),
    clock_scaled_product v σ k W (fun i => ne_of_gt (hW i)),
    affinity_eq_log_product v σ k hf hr]

end
end CXS6106n.CycleAffinity
