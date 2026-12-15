/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Lean Pool changed this file to use its module paths and pinned Mathlib. -/
module

public import LeanPool.Gisin.Basic

/-!
# Two-dimensional observables embedded in a larger space

Given an isometry `U : ℂ² → ℂᵐ` (orthonormal columns `u₀, u₁`) and a `2 × 2` matrix `W`,
`embed U W = 1 + U (W - 1) Uᴴ` acts as `W` on the span of `u₀, u₁` and as the identity on its
orthogonal complement. If `W` is a Hermitian involution, so is `embed U W`.

`corr_embed` computes the correlation of two such observables on a vector of the form
`Ψ = U D Vᵀ + R`, where `R` is orthogonal to the span of the `u`s on the left and to the span of
the `v`s on the right: the operators preserve both pieces, and the cross terms vanish.
-/

@[expose] public section

open Matrix

namespace Gisin

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `W` acting along the columns of `U`, and the identity on their orthogonal complement. -/
noncomputable def embed (U : Matrix m (Fin 2) ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix m m ℂ :=
  1 + U * (W - 1) * Uᴴ

lemma embed_isObservable {U : Matrix m (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.IsHermitian) (hW2 : W * W = 1) :
    IsObservable (embed U W) := by
  constructor
  · unfold embed IsHermitian
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_one, hW.eq, Matrix.mul_assoc]
  · unfold embed
    set X := W - 1 with hXdef
    have hX : X * X = -(X + X) := by
      rw [hXdef, sub_mul, mul_sub, mul_sub, hW2, one_mul, mul_one, one_mul]; abel
    have h1 : U * X * Uᴴ * (U * X * Uᴴ) = U * (X * X) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, h1, hX, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]
    abel

/-- `(Vᵀ)ᴴ = (Vᴴ)ᵀ`. -/
lemma conjTranspose_transpose' {p q : Type*} (V : Matrix p q ℂ) : (Vᵀ)ᴴ = (Vᴴ)ᵀ := by
  ext; simp

/-- The correlation of embedded observables on `Ψ = U D Vᵀ + R`. -/
lemma corr_embed {ψ : m × n → ℂ} {U : Matrix m (Fin 2) ℂ} {V : Matrix n (Fin 2) ℂ}
    {D : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m n ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hψ : coeff ψ = U * D * Vᵀ + R)
    (hUR : Uᴴ * R = 0) (hRV : R * (Vᴴ)ᵀ = 0) (W W' : Matrix (Fin 2) (Fin 2) ℂ) :
    corr ψ (embed U W) (embed V W') = trace (Dᴴ * (W * D * W'ᵀ)) + trace (Rᴴ * R) := by
  have hVV : Vᵀ * (Vᴴ)ᵀ = 1 := by rw [← transpose_mul, hV, transpose_one]
  have hA : embed U W * (U * D * Vᵀ + R) = U * (W * D) * Vᵀ + R := by
    unfold embed
    have e1 : U * (W - 1) * Uᴴ * (U * D * Vᵀ) = U * ((W - 1) * D) * Vᵀ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    have e2 : U * (W - 1) * Uᴴ * R = 0 := by rw [Matrix.mul_assoc, hUR, Matrix.mul_zero]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, e1, e2, add_zero, sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hB : (U * (W * D) * Vᵀ + R) * (embed V W')ᵀ = U * (W * D * W'ᵀ) * Vᵀ + R := by
    unfold embed
    rw [transpose_add, transpose_one, transpose_mul, transpose_mul, transpose_sub, transpose_one]
    have e1 : U * (W * D) * Vᵀ * ((Vᴴ)ᵀ * ((W'ᵀ - 1) * Vᵀ)) =
        U * (W * D * (W'ᵀ - 1)) * Vᵀ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᵀ (Vᴴ)ᵀ, hVV, Matrix.one_mul]
    have e2 : R * ((Vᴴ)ᵀ * ((W'ᵀ - 1) * Vᵀ)) = 0 := by
      rw [← Matrix.mul_assoc, hRV, Matrix.zero_mul]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_one, e1, e2,
      add_zero, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [corr_eq_trace, hψ, hA, hB]
  -- expand `(U D Vᵀ + R)ᴴ (U Z Vᵀ + R)`
  set Z := W * D * W'ᵀ
  have t1 : trace ((U * D * Vᵀ)ᴴ * (U * Z * Vᵀ)) = trace (Dᴴ * Z) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_transpose']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [hVV, Matrix.mul_one]
  have t2 : (U * D * Vᵀ)ᴴ * R = 0 := by
    rw [conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [hUR, Matrix.mul_zero, Matrix.mul_zero]
  have t3 : Rᴴ * (U * Z * Vᵀ) = 0 := by
    have : Rᴴ * U = 0 := by rw [← conjTranspose_conjTranspose U, ← conjTranspose_mul, hUR,
      conjTranspose_zero]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.zero_mul, Matrix.zero_mul]
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, t2, t3, add_zero,
    zero_add, trace_add, t1]

end Gisin
