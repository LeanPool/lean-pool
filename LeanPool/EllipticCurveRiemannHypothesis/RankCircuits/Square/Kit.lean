/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.Analytic.Hartley

/-! # Kits of integral bases -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open Module Real NumberField

variable (K : Type) [Field K] [NumberField K]

open scoped Classical in
/-- Size parameter for self-duality calibration. -/
def scaleCost := 2 + log (finrank ℚ K) + rdLog K

variable {K}

open scoped Classical in
/-- The matrix of the archimedean embeddings `har i (b j)` of an integral basis. -/
def harMat (b : Basis (Arch K) ℤ (𝓞 K)) : Matrix (Arch K) (Arch K) ℝ :=
  Matrix.of fun i j => har i (b j)

variable (K)

open scoped Classical in
/-- Integral-coordinate chart. Use all embeddings to index a basis.
Both changes of coordinates are bounded. -/
structure Kit where
  /-- The integral basis of `𝓞 K` indexed by the archimedean embeddings. -/
  b : Basis (Arch K) ℤ (𝓞 K)
  /-- The real matrix that is a left inverse of `harMat b`. -/
  inv : Matrix (Arch K) (Arch K) ℝ
  inv_mul : inv * harMat b = 1
  /-- The nonnegative real cost bounding both changes of coordinates by `exp cost`. -/
  cost : ℝ
  nonneg : 0 ≤ cost
  forward (i j) : |harMat b i j| ≤ exp cost
  back (i j) : |inv i j| ≤ exp cost

open scoped Classical in
/-- Self-duality calibration (only requested for Galois fields). -/
def Calibrates : Prop :=
  ∃ d : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∃ k : Kit K, k.cost ≤ scaleCost K ^ d

variable {K}

namespace Kit

open scoped Classical in
/-- The forward matrix of the kit, the embedding matrix of its basis. -/
abbrev fwd (k : Kit K) := harMat k.b
variable (k : Kit K)

open scoped Classical in
theorem mul_inv : k.fwd * k.inv = 1 := mul_eq_one_comm.mp k.inv_mul

open scoped Classical in
theorem arch_bound (i j : Arch K) : ‖i (k.b j)‖ ≤ exp k.cost :=
  norm_le_har (k.forward _ _) (k.forward _ _)

open scoped Classical in
theorem fwd_mulVec (x : 𝓞 K) :
    k.fwd.mulVec (fun i => k.b.repr x i) = fun i => har i x := by
  funext i
  change ∑ j, har i (k.b j) * _ = _
  conv => rhs; rw [← k.b.sum_repr x, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

open scoped Classical in
theorem inv_mulVec (x : 𝓞 K) :
    k.inv.mulVec (fun i => har i x) = fun i => (k.b.repr x i : ℝ) := by
  rw [← k.fwd_mulVec x, Matrix.mulVec_mulVec, k.inv_mul, Matrix.one_mulVec]

open scoped Classical in
theorem har_size {x : 𝓞 K} {B : ℝ} (h : ∀ i, |(k.b.repr x i : ℝ)| ≤ B) (i : Arch K) :
    |har i x| ≤ finrank ℚ K * (exp k.cost * B) := by
  rw [show har i x = _ from (congrFun (k.fwd_mulVec x) i).symm]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  convert Finset.sum_le_card_nsmul _ _ (exp k.cost * B) (fun j _ => ?_) using 1
  · simp [Arch, Embeddings.card]
  · rw [abs_mul]
    exact mul_le_mul (k.forward i j) (h j) (abs_nonneg _) (exp_nonneg _)

open scoped Classical in
theorem arch_size {x : 𝓞 K} {B : ℝ} (h : ∀ i, |(k.b.repr x i : ℝ)| ≤ B) (i : Arch K) :
    ‖i x‖ ≤ finrank ℚ K * (exp k.cost * B) :=
  norm_le_har (k.har_size h i) (k.har_size h _)

open scoped Classical in
theorem coord_size {x : 𝓞 K} {B : ℝ} (h : ∀ i, |har i x| ≤ B) (i : Arch K) :
    |(k.b.repr x i : ℝ)| ≤ finrank ℚ K * (exp k.cost * B) := by
  rw [show (k.b.repr x i : ℝ) = _ from (congrFun (k.inv_mulVec x) i).symm]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  convert Finset.sum_le_card_nsmul _ _ (exp k.cost * B) (fun j _ => ?_) using 1
  · simp [Arch, Embeddings.card]
  · rw [abs_mul]
    exact mul_le_mul (k.back i j) (h j) (abs_nonneg _) (exp_nonneg _)

open scoped Classical in
theorem repr_size {x : 𝓞 K} {B : ℝ} (h : ∀ i : Arch K, ‖i x‖ ≤ B) (i : Arch K) :
    |(k.b.repr x i : ℝ)| ≤ finrank ℚ K * (exp k.cost * (2 * B)) :=
  k.coord_size (fun j => le_trans (abs_har_le ..) (mul_le_mul_of_nonneg_left (h _) (by norm_num))) i

end Kit
end OAI.NumberTheory.RankCircuits.Square
