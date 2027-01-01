/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Approximate
public import LeanPool.LiYau.Vector.DGConverse

/-! # Reduction of the remaining Euclidean input to finite order approximations -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {Y : F × ℝ → ι → VectorForm.Field 𝓘(ℝ, E × F) (E × F)}
  {Φ : F × ℝ → E × F → F} {x : F} {n : ℕ}
local notation "J" => 𝓘(ℝ,E × F)
local notation "P" => F × ℝ
local notation "D" => E × F

variable [Fintype ι]

theorem orders_of_approximation (b : ∀ x, BracketRank V x)
    (h : ∀ n : ℕ, Approximation V n) : DGOrders V (euclideanCorrection V) :=
  dg_orders (fun x => all_orders (b x) (euclideanCorrection_smooth V) h)

theorem dg_of_approximation (h : ∀ V : ι → VectorForm.Field 𝓘(ℝ,F) F,
    BoundedSystem V → UniformRank V → ∀ n : ℕ, Approximation V n) : DG08 F ι :=
  fun _ V b r => orders_of_approximation r.rank (h V b r)
end
end LiYau.Varying
