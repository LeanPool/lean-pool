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

Let `B` be a symmetric bilinear form on a module `V` over a commutative ring, and let `D₁, …, D_r`
be vectors whose Gram matrix `G = (B Dᵢ Dⱼ)` is invertible. For `α : V` put `a = (B α Dᵢ)ᵢ` and
`αʰ = α − Σᵢ (G⁻¹ a)ᵢ Dᵢ`. Then `αʰ` is orthogonal to every `Dᵢ`, and
`B αʰ βʰ = B α β − aᵀ G⁻¹ b`. The scalar `aᵀ G⁻¹ b` does not depend on the basis: replacing `D`
by `T D` with `T` invertible replaces `G` by `T G Tᵀ` and `a` by `T a`. The scalar identity follows
from Mathlib's `Matrix.mul_inv_rev` and cancellation of `T` and `Tᵀ` with their inverses.

If `R` is a submodule in the radical of `W = span D ⊔ R`, a vector `α` can be corrected by an
element of `W` so as to be orthogonal to `W` iff `α` is orthogonal to `R`.

In intersection theory this is the local correction of heights at singular fibres: `D` are the
vertical cycles of a fibre modulo the radical of the intersection form.

This file adapts the [vertical correction formalization][vertical-correction] by generalizing
the bilinear correction results to commutative rings and placing them in the `LinearMap` namespace.

[vertical-correction]: https://github.com/Commutator-IO/GrothendieckArchivesProofs/blob/132f464daae6d019d5388a9afd6a0912a51d4ae9/Literature/AlgebraicGeometry/Alderliefste2612_02987VerticalCorrection.lean

## Main statements

* `LinearMap.apply_gramCorrection_eq_zero`: `B αʰ Dⱼ = 0`.
* `LinearMap.apply_gramCorrection_gramCorrection`: `B αʰ βʰ = B α β − (G⁻¹ a) ⬝ᵥ b`.
* `LinearMap.exists_add_apply_eq_zero_iff`: the radical obstruction.
-/

public section

open Matrix

namespace Matrix

variable {K : Type*} [CommRing K] {r : Type*} [Fintype r] [DecidableEq r]

/-- Mathlib's inverse formula gives the scalar congruence identity for any matrix `G`. -/
example (G T : Matrix r r K)
    (hT : IsUnit T.det) (a b : r → K) :
    (T *ᵥ a) ⬝ᵥ ((T * G * Tᵀ)⁻¹ *ᵥ (T *ᵥ b)) = a ⬝ᵥ (G⁻¹ *ᵥ b) := by
  have hTt : IsUnit Tᵀ.det := by rwa [det_transpose]
  have cancel : Tᵀ * (T * G * Tᵀ)⁻¹ * T = G⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, ← Matrix.mul_assoc Tᵀ, mul_nonsing_inv _ hTt,
      Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hT, Matrix.mul_one]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, cancel]

end Matrix

namespace LinearMap

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {r : Type*} [Fintype r]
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

private theorem gramCorrection_sub_mem_span (α : V) :
    gramCorrection B D α - α ∈ Submodule.span K (Set.range D) := by
  rw [gramCorrection, sub_right_comm, sub_self, zero_sub]
  exact Submodule.neg_mem _ <|
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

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
  have hβ := apply_gramCorrection_eq_zero_of_mem_span B D hB hG α
    (gramCorrection_sub_mem_span B D β)
  rw [map_sub, sub_eq_zero] at hβ
  rw [hβ, gramCorrection, map_sub, LinearMap.sub_apply, apply_sum_smul_left]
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
    have hv : gramCorrection B D α - α ∈ Submodule.span K (Set.range D) ⊔ R :=
      Submodule.mem_sup_left (gramCorrection_sub_mem_span B D α)
    refine ⟨_, hv, fun w hw => ?_⟩
    rw [add_sub_cancel]
    obtain ⟨d, hd, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
    have hy' := hR _ hv y hy
    rw [map_sub, LinearMap.sub_apply, hα y hy, sub_zero] at hy'
    rw [map_add, apply_gramCorrection_eq_zero_of_mem_span B D hB hG α hd, hy', add_zero]

end LinearMap
