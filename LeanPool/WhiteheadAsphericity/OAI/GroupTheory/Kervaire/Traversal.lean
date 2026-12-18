/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for this import.
-- Excerpt for the weighted band permutation, independent of spectral analysis.
module

public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.Imports

/-! Weighted permutation matrices and their unitary and self-adjoint identities. -/

@[expose] public section

namespace OAI
noncomputable section

namespace KervaireMatrix
open Matrix
variable {D : Type*} [Fintype D]

/-- The exact scalar weighted permutation attached to the oriented bands. -/
def monomial (θ : Equiv.Perm D) (u : D → ℂ) : Matrix D D ℂ :=
  open scoped Classical in
  fun i j ↦ if i = θ j then u j else 0

@[simp] lemma monomial_mul (θ τ : Equiv.Perm D) (u v : D → ℂ) :
    monomial θ u * monomial τ v = monomial (θ*τ) (fun j ↦ u (τ j)*v j) := by
  classical
  ext i j
  simp only [Matrix.mul_apply,monomial]
  rw [Finset.sum_eq_single (τ j)]
  · simp only
    change (if i = θ (τ j) then u (τ j) else 0) * v j =
      if i = θ (τ j) then u (τ j)*v j else 0
    split_ifs <;> simp
  · intro k _ hk
    simp [hk]
  · simp

omit [Fintype D] in
@[simp] lemma monomial_one [DecidableEq D] : monomial (Equiv.refl D) (fun _ ↦ 1) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [monomial,Matrix.one_apply,h]

omit [Fintype D] in
lemma monomial_star (θ : Equiv.Perm D) (u : D → ℂ) :
    star (monomial θ u) = monomial θ⁻¹ (fun j ↦ star (u (θ⁻¹ j))) := by
  ext i j
  simp only [Matrix.star_apply,monomial]
  by_cases h : j = θ i
  · subst j
    simp
  · have h' : i ≠ θ⁻¹ j := by
      intro he
      apply h
      simp [he]
    change i ≠ θ.symm j at h'
    simp [h,h']

lemma monomial_unitary [DecidableEq D] (θ : Equiv.Perm D) (u : D → ℂ)
    (hu : ∀ d, u d ∈ unitary ℂ) : monomial θ u ∈ unitary (Matrix D D ℂ) := by
  rw [Unitary.mem_iff,monomial_star,monomial_mul,monomial_mul]
  constructor
  · simp only [inv_mul_cancel]
    change monomial (Equiv.refl D) (fun j ↦ star (u (θ.symm (θ j))) * u j) = 1
    simpa only [Equiv.symm_apply_apply,funext (fun j ↦ (hu j).1)] using monomial_one (D := D)
  · simp only [mul_inv_cancel]
    change monomial (Equiv.refl D) (fun j ↦ u (θ.symm j) * star (u (θ.symm j))) = 1
    simpa only [funext (fun j ↦ (hu (θ.symm j)).2)] using monomial_one (D := D)

omit [Fintype D] in
lemma monomial_selfadjoint (θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u : D → ℂ) (hu : ∀ d, u (θ d) = star (u d)) :
    star (monomial θ u) = monomial θ u := by
  have hi : θ⁻¹ = θ := by ext d; exact (θ.injective (by simp [hθ]))
  rw [monomial_star,hi]
  congr 1
  ext d
  simp [hu]

end KervaireMatrix

end
end OAI
