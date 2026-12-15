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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Sort

/-!
# The Cauchy–Binet formula

For a `k × κ` matrix `A` over a commutative ring and a set `I` of columns, `A.maxMinor I` is the
maximal minor `det A_{·,I}` on the columns of `I` in increasing order, and `0` unless `|I| = k`.

* `Matrix.det_mul_transpose_eq_sum_maxMinor` (**Cauchy–Binet**): for `k × κ` matrices `A`, `B`,
  `det (A Bᵀ) = ∑_I det A_{·,I} det B_{·,I}`.

**Proof.** By multilinearity of the determinant in the columns of `A Bᵀ`,
`det (A Bᵀ) = ∑_{f : Fin k → κ} (∏ₐ B_{a, f a}) det [A_{b, f a}]_{b,a}`; a non-injective `f` gives
a repeated column, and the `f` with image `I` are the `e_I ∘ τ` for the increasing enumeration
`e_I` of `I` and permutations `τ`, so they sum to `det A_{·,I} det B_{·,I}`.
-/

@[expose] public section

namespace Matrix

variable {R : Type*} [CommRing R] {κ : Type*} [LinearOrder κ]

/-- The **maximal minor** of a `k × κ` matrix on the columns `I`, in increasing order; `0` unless
`|I| = k`. -/
noncomputable def maxMinor {k : ℕ} (A : Matrix (Fin k) κ R) (I : Finset κ) : R :=
  if h : I.card = k then (A.submatrix id (I.orderEmbOfFin h)).det else 0

namespace CauchyBinet

omit [LinearOrder κ] in
/-- Expanding `det (A Bᵀ)` by multilinearity in the columns of `A Bᵀ`: a sum over all column
selections `f : Fin k → κ`. -/
private lemma det_mul_transpose_eq_sum_fun [Fintype κ] {k : ℕ} (A B : Matrix (Fin k) κ R) :
    (A * Bᵀ).det = ∑ f : Fin k → κ, (∏ a, B a (f a)) * (A.submatrix id f).det := by
  simp only [det_apply', Matrix.mul_apply, transpose_apply, submatrix_apply, id,
    Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- If `e : Fin k → κ` is injective with image `I`, the maps `f : Fin k → κ` with image `I` are
exactly the `e ∘ τ` for permutations `τ`. -/
private lemma sum_image_eq_sum_perm {M : Type*} [AddCommMonoid M] [Fintype κ] {k : ℕ}
    {I : Finset κ} {e : Fin k → κ} (he : Function.Injective e) (hI : Finset.univ.image e = I)
    (F : (Fin k → κ) → M) :
    ∑ f : Fin k → κ with Finset.univ.image f = I, F f = ∑ τ : Equiv.Perm (Fin k), F (e ∘ τ) := by
  symm
  refine Finset.sum_bij (fun τ _ ↦ e ∘ τ) (fun τ _ ↦ ?_) (fun τ₁ _ τ₂ _ h ↦ ?_) (fun f hf ↦ ?_)
    (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter, ← hI, ← Finset.image_image, Finset.image_univ_equiv]
    exact ⟨Finset.mem_univ _, rfl⟩
  · exact Equiv.ext fun a ↦ he (congrFun h a)
  · rw [Finset.mem_filter] at hf
    have hmem : ∀ a, ∃ j, e j = f a := fun a ↦ by
      have : f a ∈ Finset.univ.image e := by
        rw [hI, ← hf.2]
        exact Finset.mem_image_of_mem f (Finset.mem_univ a)
      simpa using this
    choose g hg using hmem
    have hg_surj : Function.Surjective g := fun j ↦ by
      have : e j ∈ Finset.univ.image f := by
        rw [hf.2, ← hI]
        exact Finset.mem_image_of_mem e (Finset.mem_univ j)
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 this
      exact ⟨a, he (by rw [hg, ha])⟩
    exact ⟨Equiv.ofBijective g hg_surj.bijective_of_finite, Finset.mem_univ _,
      funext fun a ↦ hg a⟩

/-- The column selections `f` with image `I` contribute `det A_{·,I} det B_{·,I}`. -/
private lemma sum_fiber [Fintype κ] {k : ℕ} (A B : Matrix (Fin k) κ R) (I : Finset κ) :
    ∑ f : Fin k → κ with Finset.univ.image f = I, (∏ a, B a (f a)) * (A.submatrix id f).det =
      A.maxMinor I * B.maxMinor I := by
  unfold maxMinor
  split_ifs with h
  · rw [sum_image_eq_sum_perm (I.orderEmbOfFin h).injective (I.image_orderEmbOfFin_univ h),
      ← det_transpose (B.submatrix id _), det_apply' (B.submatrix id _)ᵀ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [show A.submatrix id (I.orderEmbOfFin h ∘ τ) =
      (A.submatrix id (I.orderEmbOfFin h)).submatrix id τ from rfl, det_permute']
    simp only [Function.comp_apply, transpose_apply, submatrix_apply, id]
    ring
  · rw [zero_mul]
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    rw [Finset.mem_filter] at hf
    have hf' : ¬ Function.Injective f := fun hinj ↦ h <| by
      rw [← hf.2, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simpa [Function.Injective] using hf'
    rw [det_zero_of_column_eq hne fun b ↦ by simp [hij], mul_zero]

end CauchyBinet

/-- **The Cauchy–Binet formula**: `det (A Bᵀ) = ∑_I det A_{·,I} det B_{·,I}` for `k × κ`
matrices. -/
theorem det_mul_transpose_eq_sum_maxMinor [Fintype κ] {k : ℕ} (A B : Matrix (Fin k) κ R) :
    (A * Bᵀ).det = ∑ I : Finset κ, A.maxMinor I * B.maxMinor I := by
  rw [CauchyBinet.det_mul_transpose_eq_sum_fun,
    ← Finset.sum_fiberwise Finset.univ (fun f : Fin k → κ ↦ Finset.univ.image f)]
  exact Finset.sum_congr rfl fun I _ ↦ CauchyBinet.sum_fiber A B I

end Matrix
