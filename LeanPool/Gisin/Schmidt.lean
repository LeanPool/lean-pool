/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Lean Pool changed this file to use its module paths and pinned Mathlib. -/
module

public import LeanPool.Gisin.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Two Schmidt terms of a non-product vector

A vector `ψ` of the joint system is a product vector, or it has two Schmidt terms split off
exactly: `Ψ = U D Vᵀ + R` with `U`, `V` isometries `ℂ² → ℂᵐ`, `ℂ² → ℂⁿ`, `D = diag(σ₀, σ₁)` with
`σ₀, σ₁ > 0`, and a remainder `R` with `Uᴴ R = 0` and `R (Vᴴ)ᵀ = 0`.

The proof avoids a full singular value decomposition. If `Ψ Ψᴴ` has at most one non-zero
eigenvalue, the eigenvector expansion `Ψ = Σₖ eₖ (eₖᴴ Ψ)` has at most one non-zero term (an
eigenvector `e` with eigenvalue `0` has `eᴴ Ψ = 0`), so `ψ` is a product. Otherwise take
orthonormal eigenvectors `u₀, u₁` with eigenvalues `λ₀, λ₁ > 0`, `σₖ = √λₖ`, and
`conj(vₖ) = Ψᴴ uₖ / σₖ`; then `R = Ψ - U Uᴴ Ψ`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Gisin

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
/-- If `(Ψ Ψᴴ) e = 0`, then `eᴴ Ψ = 0`. -/
lemma vecMul_eq_zero_of_mulVec_eq_zero {Ψ : Matrix m n ℂ} {e : m → ℂ}
    (he : (Ψ * Ψᴴ) *ᵥ e = 0) : star e ᵥ* Ψ = 0 := by
  have h2 : star e ᵥ* Ψ = star (Ψᴴ *ᵥ e) := by rw [star_mulVec, conjTranspose_conjTranspose]
  have h : star (Ψᴴ *ᵥ e) ⬝ᵥ (Ψᴴ *ᵥ e) = 0 := by
    rw [← h2, ← dotProduct_mulVec, mulVec_mulVec, he, dotProduct_zero]
  rw [h2, dotProduct_star_self_eq_zero.1 h, star_zero]

omit [DecidableEq m] [DecidableEq n] in
/-- A vector is a product vector, or two of its Schmidt terms can be split off exactly. -/
theorem isProduct_or_exists_two_schmidt (ψ : m × n → ℂ) :
    IsProduct ψ ∨ ∃ (U : Matrix m (Fin 2) ℂ) (V : Matrix n (Fin 2) ℂ) (σ : Fin 2 → ℝ)
      (R : Matrix m n ℂ), Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ k, 0 < σ k) ∧
        coeff ψ = U * diagonal (fun k => (σ k : ℂ)) * Vᵀ + R ∧ Uᴴ * R = 0 ∧
          R * (Vᴴ)ᵀ = 0 := by
  classical
  set Ψ := coeff ψ with hΨ
  have hP := posSemidef_self_mul_conjTranspose Ψ
  have hH : (Ψ * Ψᴴ).IsHermitian := hP.1
  set e := hH.eigenvectorBasis
  set lam := hH.eigenvalues
  have hlam : ∀ k, 0 ≤ lam k := fun k => hP.eigenvalues_nonneg k
  have heig : ∀ k, (Ψ * Ψᴴ) *ᵥ ⇑(e k) = (lam k : ℂ) • ⇑(e k) := fun k => by
    rw [hH.mulVec_eigenvectorBasis k]
    ext i
    rw [Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have hon : ∀ k l, ∑ i, star (e k i) * e l i = if k = l then 1 else 0 := fun k l => by
    have := orthonormal_iff_ite.1 e.orthonormal k l
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  by_cases h : ∃ k₁ k₂, k₁ ≠ k₂ ∧ lam k₁ ≠ 0 ∧ lam k₂ ≠ 0
  · obtain ⟨k₁, k₂, hne, h₁, h₂⟩ := h
    right
    let κ : Fin 2 → m := ![k₁, k₂]
    have hκ : Function.Injective κ := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [κ, eq_comm]
    have hlk : ∀ k, lam (κ k) ≠ 0 := by
      intro k; fin_cases k <;> simpa [κ]
    let σ : Fin 2 → ℝ := fun k => Real.sqrt (lam (κ k))
    have hσ : ∀ k, 0 < σ k := fun k =>
      Real.sqrt_pos.2 (lt_of_le_of_ne (hlam _) (Ne.symm (hlk k)))
    have hσσ : ∀ k, (σ k : ℂ) * σ k = lam (κ k) := fun k => by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam _)]
    let U : Matrix m (Fin 2) ℂ := Matrix.of fun i k => e (κ k) i
    let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun k => (σ k : ℂ)
    let Dinv : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun k => ((σ k : ℂ))⁻¹
    let Λ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun k => (lam (κ k) : ℂ)
    have hU : Uᴴ * U = 1 := by
      ext k l
      simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, hon, Matrix.one_apply,
        hκ.eq_iff]
    have hHU : (Ψ * Ψᴴ) * U = U * Λ := by
      ext i k
      rw [Matrix.mul_diagonal]
      change ((Ψ * Ψᴴ) *ᵥ ⇑(e (κ k))) i = _
      rw [heig, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    have hσ0 : ∀ k, (σ k : ℂ) ≠ 0 := fun k => Complex.ofReal_ne_zero.2 (hσ k).ne'
    have hDinvH : Dinvᴴ = Dinv := by
      rw [diagonal_conjTranspose]; congr 1; ext k; simp
    have hDD : D * Dinv = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext k; exact mul_inv_cancel₀ (hσ0 k)
    have hDLD : Dinv * Λ * Dinv = 1 := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext k
      rw [← hσσ k]; field_simp; exact div_self (hσ0 k)
    let Vb : Matrix n (Fin 2) ℂ := Ψᴴ * U * Dinv
    let V : Matrix n (Fin 2) ℂ := (Vbᴴ)ᵀ
    have hV1 : (Vᴴ)ᵀ = Vb := by ext; simp [V]
    have hVt : Vᵀ = Vbᴴ := by ext; simp [V]
    have hVh : Vᴴ = Vbᵀ := by ext; simp [V]
    let R : Matrix m n ℂ := Ψ - U * Uᴴ * Ψ
    have hVbH : Vbᴴ = Dinv * Uᴴ * Ψ := by
      simp only [Vb, conjTranspose_mul, conjTranspose_conjTranspose, hDinvH, Matrix.mul_assoc]
    refine ⟨U, V, σ, R, hU, ?_, hσ, ?_, ?_, ?_⟩
    · -- `Vᴴ V = (Vbᴴ Vb)ᵀ = (Dinv Uᴴ (Ψ Ψᴴ) U Dinv)ᵀ = 1`
      rw [hVh, show V = (Vbᴴ)ᵀ from rfl, ← transpose_mul, hVbH]
      have : Dinv * Uᴴ * Ψ * Vb = Dinv * Λ * Dinv := by
        simp only [Vb, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Ψ Ψᴴ, ← Matrix.mul_assoc (Ψ * Ψᴴ) U, hHU, ← Matrix.mul_assoc Uᴴ,
          ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
      rw [this, hDLD, transpose_one]
    · -- `Ψ = U D Vᵀ + R`
      rw [hVt, hVbH]
      have : U * D * (Dinv * Uᴴ * Ψ) = U * Uᴴ * Ψ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D Dinv, hDD, Matrix.one_mul]
      rw [this]; simp only [R]; abel
    · -- `Uᴴ R = 0`
      simp only [R, Matrix.mul_sub, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
    · -- `R (Vᴴ)ᵀ = 0`
      rw [hV1]
      simp only [R, Vb, Matrix.sub_mul]
      have e1 : Ψ * (Ψᴴ * U * Dinv) = U * Λ * Dinv := by
        rw [← hHU]; simp only [Matrix.mul_assoc]
      have e2 : U * Uᴴ * Ψ * (Ψᴴ * U * Dinv) = U * Λ * Dinv := by
        have : U * Uᴴ * Ψ * (Ψᴴ * U * Dinv) = U * (Uᴴ * ((Ψ * Ψᴴ) * U)) * Dinv := by
          simp only [Matrix.mul_assoc]
        rw [this, hHU, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
      rw [e1, e2, sub_self]
  · left
    push Not at h
    -- the eigenvector expansion `Ψ = E (Eᴴ Ψ)`
    set E : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ)
    have hE : E * Eᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.property
      rwa [star_eq_conjTranspose] at this
    let r : m → n → ℂ := fun k => star ⇑(e k) ᵥ* Ψ
    have hr : ∀ k, lam k = 0 → r k = 0 := fun k hk =>
      vecMul_eq_zero_of_mulVec_eq_zero (by rw [heig k, hk, Complex.ofReal_zero, zero_smul])
    have hexp : ∀ i j, ψ (i, j) = ∑ k, e k i * r k j := by
      intro i j
      have h1 : Ψ = E * (Eᴴ * Ψ) := by rw [← Matrix.mul_assoc, hE, Matrix.one_mul]
      have h2 := congrFun (congrFun h1 i) j
      rw [hΨ, coeff_apply] at h2
      rw [h2]
      rfl
    by_cases hz : ∃ k₀, lam k₀ ≠ 0
    · obtain ⟨k₀, hk₀⟩ := hz
      refine ⟨⇑(e k₀), r k₀, fun i j => ?_⟩
      rw [hexp, Finset.sum_eq_single k₀]
      · intro k _ hk
        rw [hr k (h k₀ k (Ne.symm hk) hk₀), Pi.zero_apply, mul_zero]
      · simp
    · push Not at hz
      refine ⟨0, 0, fun i j => ?_⟩
      rw [hexp]
      simp [hr _ (hz _)]

end Gisin
