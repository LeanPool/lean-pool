/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry

/-! Orthogonal base and height coordinates used for an actual stretched cone. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric

/-- First k coordinates followed by a height coordinate. -/
noncomputable def joinHeight {k : ℕ} (x : Space k) (z : ℝ) : Space (k + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun i => x i) z)

@[simp] theorem joinHeight_first {k : ℕ} (x : Space k) (z : ℝ) (i : Fin k) :
    joinHeight x z i.castSucc = x i := by
  simp [joinHeight]

@[simp] theorem joinHeight_last {k : ℕ} (x : Space k) (z : ℝ) :
    joinHeight x z (Fin.last k) = z := by
  simp [joinHeight]

/-- Diagonal multiplication in Euclidean coordinates. -/
noncomputable def diagonalMap {k : ℕ} (w : Fin k → ℝ) (x : Space k) : Space k :=
  WithLp.toLp 2 (fun i => w i * x i)

@[simp] theorem diagonalMap_apply {k : ℕ} (w : Fin k → ℝ) (x : Space k) (i : Fin k) :
    diagonalMap w x i = w i * x i := rfl

/-- Drop the last coordinate of a vector. -/
noncomputable def horizontalPart {k : ℕ} (p : Space (k + 1)) : Space k :=
  WithLp.toLp 2 (fun i => p i.castSucc)

@[simp] theorem horizontalPart_apply {k : ℕ} (p : Space (k + 1)) (i : Fin k) :
    horizontalPart p i = p i.castSucc := rfl

@[simp] theorem horizontalPart_join {k : ℕ} (x : Space k) (z : ℝ) :
    horizontalPart (joinHeight x z) = x := by ext i; simp

/-- Coordinates for the ellipsoidal base. -/
noncomputable def baseEquiv {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) :
    Space k ≃ₗ[ℝ] Space k where
  toFun := diagonalMap w
  invFun := diagonalMap (fun i => (w i)⁻¹)
  left_inv x := by ext i; simp [(hw _).ne']
  right_inv x := by ext i; simp [(hw _).ne']
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm, smul_eq_mul]

/-- The stretch taking the standard cone to the cone with base radii w and height H. -/
noncomputable def stretchedConeMap {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (H : ℝ) (hH : 0 < H) : (Space k × ℝ) ≃ₗ[ℝ] Space (k + 1) where
  toFun p := joinHeight (diagonalMap w p.1) (H * p.2)
  invFun p := (diagonalMap (fun i => (w i)⁻¹) (horizontalPart p), (H⁻¹) * p (Fin.last k))
  left_inv p := by
    apply Prod.ext
    · ext i; simp [(hw _).ne']
    · simp [hH.ne']
  right_inv p := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hH.ne']
    · simp [(hw _).ne']
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [smul_eq_mul, mul_left_comm]

/-- Squared distance splits into horizontal and vertical squared distances. -/
theorem joinHeight_dist_sq {k : ℕ} (x y : Space k) (a b : ℝ) :
    dist (joinHeight x a) (joinHeight y b) ^ 2 = dist x y ^ 2 + (a - b) ^ 2 := by
  simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  rw [Fin.sum_univ_castSucc]
  simp

theorem joinHeight_zero_isometry {k : ℕ} : Isometry (fun x : Space k => joinHeight x 0) := by
  apply Isometry.of_dist_eq
  intro x y
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simpa using joinHeight_dist_sq x y 0 0)

/-- A uniform bound on the coordinate multipliers bounds the Euclidean Lipschitz constant. -/
theorem diagonalMap_lipschitz {k : ℕ} (w : Fin k → ℝ) (M : NNReal)
    (hw : ∀ i, |w i| ≤ M) : LipschitzWith M (diagonalMap w) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg M.coe_nonneg dist_nonneg)).mp
  rw [mul_pow]
  simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, diagonalMap_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg (w i)) (hw i) 2

end OpaqueSets
