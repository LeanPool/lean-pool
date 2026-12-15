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
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The tangential Jacobian of orthogonal projection in coordinates adapted
to the slicing plane. -/

@[expose] public section

namespace OpaqueSets

open scoped BigOperators

/-- The offset coordinate vectors projected onto the hyperplane perpendicular
to a unit normal. The last two coordinates span the slicing plane. -/
noncomputable def tangentOffsetRows {m : ℕ} (ν : Fin m ⊕ Fin 2 → ℝ) : Matrix (Fin m)
  (Fin m ⊕ Fin 2) ℝ :=
  fun i a => (if a = Sum.inl i then 1 else 0) - ν (Sum.inl i) * ν a

/-- The rectangular tangential projection has squared Jacobian equal to the
squared length of the projection of the unit normal onto the slicing plane.
This includes rank-deficient projections and the empty offset matrix in dimension two. -/
theorem tangential_projection_gram_det {m : ℕ} (ν : Fin m ⊕ Fin 2 → ℝ)
    (hn : ∑ a, (ν a) ^ 2 = 1) :
    (tangentOffsetRows ν * (tangentOffsetRows ν).transpose).det =
      ∑ a : Fin 2, (ν (.inr a)) ^ 2 := by
  classical
  let u (i : Fin m) := ν (.inl i)
  let e (i : Fin m) (a : Fin m ⊕ Fin 2) : ℝ := if a = Sum.inl i then 1 else 0
  have spike (i : Fin m) (w : Fin m ⊕ Fin 2 → ℝ) : (∑ a, e i a * w a) = w (.inl i) := by
    simp [e, ite_mul]
  have gram : tangentOffsetRows ν * (tangentOffsetRows ν).transpose =
      1 - Matrix.replicateCol Unit u * Matrix.replicateRow Unit u := by
    ext i j
    change (∑ a, (e i a - u i * ν a) * (e j a - u j * ν a)) = _
    calc
      _ = ∑ a, (e i a * e j a - u j * (e i a * ν a) - u i * (e j a * ν a) +
          (u i * u j) * (ν a) ^ 2) := Finset.sum_congr rfl (fun _ _ => by ring)
      _ = e j (.inl i) - u j * u i - u i * u j + u i * u j := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          spike, hn, mul_one, u]
      _ = _ := by
        simp [e, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
          Matrix.replicateCol_apply, Matrix.replicateRow_apply]
        ring
  have splitNorm : (∑ i, (u i) ^ 2) + (∑ a : Fin 2, (ν (.inr a)) ^ 2) = 1 := by
    simpa only [Fintype.sum_sum_type, u] using hn
  rw [gram, Matrix.det_one_sub_mul_comm, Matrix.det_unique, Matrix.sub_apply,
    Matrix.one_apply_eq, Matrix.replicateRow_mul_replicateCol_apply]
  change 1 - (∑ i, u i * u i) = _
  simp only [← pow_two]
  linarith only [splitNorm]

end OpaqueSets
