/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors, Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Correcting a vector to be orthogonal to finitely many vectors

Let `B` be a symmetric bilinear form on a vector space `V` and `D₁, …, D_r` vectors whose Gram
matrix `G = (B Dᵢ Dⱼ)` is invertible. For `α : V` put `a = (B α Dᵢ)ᵢ` and
`αʰ = α − Σᵢ (G⁻¹ a)ᵢ Dᵢ`. Then `αʰ` is orthogonal to every `Dᵢ`, and
`B αʰ βʰ = B α β − aᵀ G⁻¹ b`. The scalar `aᵀ G⁻¹ b` does not depend on the basis: replacing `D`
by `T D` with `T` invertible replaces `G` by `T G Tᵀ` and `a` by `T a`.

If `R` is a subspace in the radical of `W = span D ⊔ R`, a vector `α` can be corrected by an
element of `W` so as to be orthogonal to `W` iff `α` is orthogonal to `R`.

In intersection theory this is the local correction of heights at singular fibres: `D` are the
vertical cycles of a fibre modulo the radical of the intersection form.

This file adapts the [vertical correction formalization][vertical-correction] by placing the
general algebraic results in the `Matrix` and `LinearMap` namespaces and omitting the examples
and archive registration.

[vertical-correction]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/132f464daae6d019d5388a9afd6a0912a51d4ae9/Literature/AlgebraicGeometry/Alderliefste2612_02987VerticalCorrection.lean

## Main statements

* `LinearMap.apply_gramCorrection_eq_zero`: `B αʰ Dⱼ = 0`.
* `LinearMap.apply_gramCorrection_gramCorrection`: `B αʰ βʰ = B α β − (G⁻¹ a) ⬝ᵥ b`.
* `LinearMap.exists_add_apply_eq_zero_iff`: the radical obstruction.
* `Matrix.mulVec_dotProduct_conj_inv_mulVec`: `(T a)ᵀ (T G Tᵀ)⁻¹ (T b) = aᵀ G⁻¹ b`.
-/

public section

open Matrix

namespace Matrix

variable {K : Type*} [Field K] {r : Type*} [Fintype r] [DecidableEq r]

/-- The scalar `aᵀ G⁻¹ b` is invariant under the congruence `G ↦ T G Tᵀ`, `a ↦ T a`,
`b ↦ T b`, for `T` invertible. -/
theorem mulVec_dotProduct_conj_inv_mulVec (G T : Matrix r r K) (hG : IsUnit G.det)
    (hT : IsUnit T.det) (a b : r → K) :
    (T *ᵥ a) ⬝ᵥ ((T * G * Tᵀ)⁻¹ *ᵥ (T *ᵥ b)) = a ⬝ᵥ (G⁻¹ *ᵥ b) := by
  have hTt : IsUnit Tᵀ.det := by rwa [det_transpose]
  have hM : IsUnit (T * G * Tᵀ).det := by
    rw [det_mul, det_mul]
    exact (hT.mul hG).mul hTt
  have e1 : T * G * Tᵀ * Tᵀ⁻¹ = T * G := by
    rw [Matrix.mul_assoc (T * G), mul_nonsing_inv _ hTt, Matrix.mul_one]
  have key : Tᵀ * (T * G * Tᵀ)⁻¹ * T * G = 1 := by
    calc Tᵀ * (T * G * Tᵀ)⁻¹ * T * G = Tᵀ * (T * G * Tᵀ)⁻¹ * (T * G) := by
          simp only [Matrix.mul_assoc]
      _ = Tᵀ * (T * G * Tᵀ)⁻¹ * (T * G * Tᵀ * Tᵀ⁻¹) := by rw [e1]
      _ = Tᵀ * ((T * G * Tᵀ)⁻¹ * (T * G * Tᵀ)) * Tᵀ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hM, Matrix.mul_one, mul_nonsing_inv _ hTt]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    ← inv_eq_left_inv key]

end Matrix

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {r : Type*} [Fintype r]
  [DecidableEq r]

/-- The Gram matrix `(B Dᵢ Dⱼ)ᵢⱼ` of a family `D` for a bilinear form `B`. -/
def bilinGram (B : V →ₗ[K] V →ₗ[K] K) (D : r → V) : Matrix r r K :=
  Matrix.of fun i j => B (D i) (D j)

/-- The column `(B α Dᵢ)ᵢ`. -/
def bilinCol (B : V →ₗ[K] V →ₗ[K] K) (D : r → V) (α : V) : r → K := fun i => B α (D i)

/-- The correction `α − Σᵢ (G⁻¹ a)ᵢ Dᵢ` of `α` along `D`. -/
noncomputable def gramCorrection (B : V →ₗ[K] V →ₗ[K] K) (D : r → V) (α : V) : V :=
  α - ∑ i, ((bilinGram B D)⁻¹ *ᵥ bilinCol B D α) i • D i

variable (B : V →ₗ[K] V →ₗ[K] K) (D : r → V)

omit [Fintype r] [DecidableEq r] in
theorem bilinGram_transpose (hB : ∀ x y, B x y = B y x) : (bilinGram B D)ᵀ = bilinGram B D := by
  ext i j
  simp [bilinGram, hB (D i) (D j)]

omit [DecidableEq r] in
theorem apply_sum_smul_left (c : r → K) (y : V) :
    B (∑ i, c i • D i) y = ∑ i, c i * B (D i) y := by
  simp [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

omit [DecidableEq r] in
theorem apply_sum_smul_right (c : r → K) (y : V) :
    B y (∑ i, c i • D i) = ∑ i, c i * B y (D i) := by
  simp [map_sum, map_smul, smul_eq_mul]

/-- The corrected vector is orthogonal to every `Dⱼ`. -/
theorem apply_gramCorrection_eq_zero (hB : ∀ x y, B x y = B y x) (hG : IsUnit (bilinGram B D).det)
    (α : V) (j : r) : B (gramCorrection B D α) (D j) = 0 := by
  set x := (bilinGram B D)⁻¹ *ᵥ bilinCol B D α with hx
  have key : (bilinGram B D) *ᵥ x = bilinCol B D α := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]
  have hsum : ∑ i, x i * B (D i) (D j) = bilinCol B D α j := by
    rw [← key]
    simp only [mulVec, dotProduct, bilinGram, of_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hB (D i) (D j), mul_comm]
  rw [gramCorrection, ← hx, map_sub, LinearMap.sub_apply, apply_sum_smul_left, hsum, bilinCol,
    sub_self]

/-- The corrected vector is orthogonal to the span of `D`. -/
theorem apply_gramCorrection_eq_zero_of_mem_span (hB : ∀ x y, B x y = B y x)
    (hG : IsUnit (bilinGram B D).det) (α : V) {w : V}
    (hw : w ∈ Submodule.span K (Set.range D)) : B (gramCorrection B D α) w = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact apply_gramCorrection_eq_zero B D hB hG α j
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- `B αʰ βʰ = B α β − (G⁻¹ a) ⬝ᵥ b`. -/
theorem apply_gramCorrection_gramCorrection (hB : ∀ x y, B x y = B y x)
    (hG : IsUnit (bilinGram B D).det) (α β : V) :
    B (gramCorrection B D α) (gramCorrection B D β) =
      B α β - ((bilinGram B D)⁻¹ *ᵥ bilinCol B D α) ⬝ᵥ bilinCol B D β := by
  have h1 : B (gramCorrection B D α) (gramCorrection B D β) = B (gramCorrection B D α) β := by
    rw [show gramCorrection B D β = β - ∑ i, ((bilinGram B D)⁻¹ *ᵥ bilinCol B D β) i • D i
      from rfl, map_sub, apply_sum_smul_right, sub_eq_self]
    exact Finset.sum_eq_zero fun i _ => by rw [apply_gramCorrection_eq_zero B D hB hG, mul_zero]
  rw [h1, gramCorrection, map_sub, LinearMap.sub_apply, apply_sum_smul_left]
  congr 1
  simp only [dotProduct, bilinCol]
  exact Finset.sum_congr rfl fun i _ => by rw [hB (D i) β]

/-- The correction term in the symmetric form `aᵀ G⁻¹ b`. -/
theorem inv_mulVec_bilinCol_dotProduct (hB : ∀ x y, B x y = B y x) (α β : V) :
    ((bilinGram B D)⁻¹ *ᵥ bilinCol B D α) ⬝ᵥ bilinCol B D β =
      bilinCol B D α ⬝ᵥ ((bilinGram B D)⁻¹ *ᵥ bilinCol B D β) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, bilinGram_transpose B D hB]

/-- **The radical obstruction.** With `R` in the radical of `W = span D ⊔ R`, a vector `α` can be
corrected by an element of `W` so as to be orthogonal to `W` iff `α` is orthogonal to `R`;
`gramCorrection` does it. -/
theorem exists_add_apply_eq_zero_iff (hB : ∀ x y, B x y = B y x)
    (hG : IsUnit (bilinGram B D).det) (R : Submodule K V)
    (hR : ∀ x ∈ Submodule.span K (Set.range D) ⊔ R, ∀ y ∈ R, B x y = 0) (α : V) :
    (∃ v ∈ Submodule.span K (Set.range D) ⊔ R,
        ∀ w ∈ Submodule.span K (Set.range D) ⊔ R, B (α + v) w = 0) ↔
      ∀ y ∈ R, B α y = 0 := by
  constructor
  · rintro ⟨v, hv, h⟩ y hy
    have := h y (Submodule.mem_sup_right hy)
    rwa [map_add, LinearMap.add_apply, hR v hv y hy, add_zero] at this
  · intro hα
    have hsum : ∑ i, ((bilinGram B D)⁻¹ *ᵥ bilinCol B D α) i • D i ∈
        Submodule.span K (Set.range D) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨-(∑ i, ((bilinGram B D)⁻¹ *ᵥ bilinCol B D α) i • D i),
      Submodule.neg_mem _ (Submodule.mem_sup_left hsum), fun w hw => ?_⟩
    rw [← sub_eq_add_neg, ← gramCorrection]
    obtain ⟨d, hd, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add, apply_gramCorrection_eq_zero_of_mem_span B D hB hG α hd, zero_add,
      gramCorrection, map_sub, LinearMap.sub_apply, hα y hy, zero_sub, neg_eq_zero,
      apply_sum_smul_left]
    exact Finset.sum_eq_zero fun i _ => by
      rw [hR (D i) (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)) y hy, mul_zero]

end LinearMap
