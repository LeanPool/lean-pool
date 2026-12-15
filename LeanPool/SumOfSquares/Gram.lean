/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.SumSq
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Sums of squares from positive semidefinite matrices

* `SoS.isSumSq_quad_form`: the quadratic form `xᵀ M x = ∑ᵢ ∑ⱼ Mᵢⱼ xᵢ xⱼ` of a positive
  semidefinite matrix `M` is a sum of squares, `∑ₖ λₖ (uₖᵀ x)²` for the eigenvalues `λₖ ≥ 0` and
  orthonormal eigenvectors `uₖ` of `M`.
* `SoS.exists_gram_of_nonneg`: a symmetric real kernel `K` with `∑ₐ ∑_b K a b xₐ x_b ≥ 0` for
  every real `x` has a Gram factorization `K a b = ∑ₖ B k a B k b`.
* `SoS.isSumSq_kernel`: so `∑ₐ ∑_b K a b uₐ u_b` is a sum of squares for polynomials `uₐ`, and so
  is `⟨u, u⟩ ⟨v, v⟩ - ⟨u, v⟩²` for its bilinear form (`SoS.isSumSq_kernel_mul_sub_sq`, by
  Lagrange's identity).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι]

/-! ### Nonnegative kernels at polynomials -/

/-- **Gram factorization**: a symmetric real kernel with `∑ₐ ∑_b K a b xₐ x_b ≥ 0` for every
real `x` is `K a b = ∑ₖ B k a B k b`. -/
theorem exists_gram_of_nonneg {κ : Type*} [Fintype κ] {K : κ → κ → ℝ}
    (hK : ∀ a b, K a b = K b a) (hpos : ∀ x : κ → ℝ, 0 ≤ ∑ a, ∑ b, K a b * (x a * x b)) :
    ∃ B : κ → κ → ℝ, ∀ a b, K a b = ∑ k, B k a * B k b := by
  classical
  have hM : (Matrix.of K).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun a b ↦ by simp [hK]) fun x ↦ ?_
    have e : dotProduct (star x) ((Matrix.of K).mulVec x) = ∑ a, ∑ b, K a b * (x a * x b) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    rw [e]
    exact hpos x
  set U : Matrix κ κ ℝ := (hM.1.eigenvectorUnitary : Matrix κ κ ℝ)
  set l := hM.1.eigenvalues
  refine ⟨fun k a ↦ √(l k) * U a k, fun a b ↦ ?_⟩
  have hent : Matrix.of K a b = ∑ k, U a k * l k * U b k := by
    conv_lhs => rw [hM.1.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp [U, l, Matrix.mul_diagonal, Matrix.star_apply]
  rw [Matrix.of_apply] at hent
  rw [hent]
  refine sum_congr rfl fun k _ ↦ ?_
  linear_combination (-(U a k * U b k)) * Real.mul_self_sqrt (hM.eigenvalues_nonneg k)

section Kernel

variable {κ σ : Type*} [Fintype κ]

/-- With a Gram factorization `K a b = ∑ₖ B k a B k b`, the bilinear form of `K` at polynomials
is `∑ₖ pₖ qₖ` for linear combinations `pₖ`, `qₖ`. -/
private theorem sum_kernel_eq {K B : κ → κ → ℝ} (hB : ∀ a b, K a b = ∑ k, B k a * B k b)
    (u v : κ → MvPolynomial σ ℝ) :
    ∑ a, ∑ b, C (K a b) * (u a * v b) =
      ∑ k, (∑ a, C (B k a) * u a) * ∑ b, C (B k b) * v b :=
  calc ∑ a, ∑ b, C (K a b) * (u a * v b)
      = ∑ a, ∑ b, ∑ k, C (B k a) * u a * (C (B k b) * v b) := by
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
        rw [hB, map_sum, sum_mul]
        exact sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
    _ = ∑ a, ∑ k, ∑ b, C (B k a) * u a * (C (B k b) * v b) :=
        sum_congr rfl fun a _ ↦ sum_comm
    _ = ∑ k, ∑ a, ∑ b, C (B k a) * u a * (C (B k b) * v b) := sum_comm
    _ = _ := sum_congr rfl fun k _ ↦ by rw [sum_mul_sum]

/-- **A nonnegative kernel at polynomials is a sum of squares**: if a symmetric real kernel has
`∑ₐ ∑_b K a b xₐ x_b ≥ 0` for every real `x`, then `∑ₐ ∑_b K a b uₐ u_b` is a sum of squares for
polynomials `uₐ`. -/
theorem isSumSq_kernel {K : κ → κ → ℝ} (hK : ∀ a b, K a b = K b a)
    (hpos : ∀ x : κ → ℝ, 0 ≤ ∑ a, ∑ b, K a b * (x a * x b)) (u : κ → MvPolynomial σ ℝ) :
    IsSumSq (∑ a, ∑ b, C (K a b) * (u a * u b)) := by
  obtain ⟨B, hB⟩ := exists_gram_of_nonneg hK hpos
  rw [sum_kernel_eq hB]
  exact IsSumSq.sum_mul_self _ _

/-- **The Cauchy–Schwarz inequality for a nonnegative kernel at polynomials**: with
`⟨u, v⟩ = ∑ₐ ∑_b K a b uₐ v_b` for a kernel as in `SoS.isSumSq_kernel`,
`⟨u, u⟩ ⟨v, v⟩ - ⟨u, v⟩²` is a sum of squares. -/
theorem isSumSq_kernel_mul_sub_sq {K : κ → κ → ℝ} (hK : ∀ a b, K a b = K b a)
    (hpos : ∀ x : κ → ℝ, 0 ≤ ∑ a, ∑ b, K a b * (x a * x b)) (u v : κ → MvPolynomial σ ℝ) :
    IsSumSq ((∑ a, ∑ b, C (K a b) * (u a * u b)) * (∑ a, ∑ b, C (K a b) * (v a * v b)) -
      (∑ a, ∑ b, C (K a b) * (u a * v b)) ^ 2) := by
  obtain ⟨B, hB⟩ := exists_gram_of_nonneg hK hpos
  rw [sum_kernel_eq hB, sum_kernel_eq hB, sum_kernel_eq hB]
  simpa only [sq] using isSumSq_lagrange univ (fun k ↦ ∑ a, C (B k a) * u a)
    (fun k ↦ ∑ b, C (B k b) * v b)

end Kernel

/-- **A positive semidefinite quadratic form is a sum of squares**: `xᵀ M x` for a positive
semidefinite `M`. -/
theorem isSumSq_quad_form {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    IsSumSq (∑ i, ∑ j, C (M i j) * X i * X j : MvPolynomial ι ℝ) := by
  have hsymm : ∀ a b, M a b = M b a := fun a b ↦ by
    simpa using congrFun (congrFun hM.1.eq b) a
  have hpos : ∀ x : ι → ℝ, 0 ≤ ∑ a, ∑ b, M a b * (x a * x b) := fun x ↦ by
    have := hM.dotProduct_mulVec_nonneg x
    simp only [star_trivial, dotProduct, Matrix.mulVec, mul_sum] at this
    refine this.trans_eq (sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring)
  simpa only [mul_assoc] using isSumSq_kernel hsymm hpos X

end SoS
