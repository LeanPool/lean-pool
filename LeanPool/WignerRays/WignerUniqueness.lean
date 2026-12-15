/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool contributors for integration and the pinned toolchain. -/

module

public import LeanPool.WignerRays.WignerRigidity
import TauCeti.LinearAlgebra.Projectivization.Action

/-!
# Wigner uniqueness: the inducing (anti)unitary is unique up to phase

The **uniqueness clause** of Wigner's theorem, in the vocabulary of
`wigner_rigidity`'s conclusion (`projMap` of a `≃ₗᵢ[ℂ]`, antiunitary branch
through `conjProj`):

- `Projectivization.exists_unit_smul_of_projMap_eq` — two linear isometry
  equivalences with the same projective action differ by a global unit-modulus
  phase: `e₂ = c • e₁` pointwise with `‖c‖ = 1` (any complex inner-product
  space, subsingleton case included).
- `Projectivization.conjProj_conjProj` — `conjProj` is an involution on
  `ℂℙ^{N-1}` (hence surjective).
- `Projectivization.exists_unit_smul_of_projMap_conjProj_eq` — the antiunitary
  twin: two inducers of the same antiunitary ray map (`projMap e ∘ conjProj`)
  differ by a global unit-modulus phase.

Together with `wigner_rigidity` (existence) this gives the classical statement:
every transition-probability-preserving map is induced by a unitary or
antiunitary operator, **unique up to a global phase within its branch**.

The shared scalarity step uses `TauCeti.Projectivization.forall_smul_eq_iff_exists_smul`.
The isometry condition forces the scalar to have modulus one.

*Provenance:* adapted from `zblore/wigner-lean` at
`5f5c8784bdc789cf846073f80e2e23997475e52a`, originally from
`zblore/csd-lean4` (`0d713bee`). This port
uses Tau Ceti’s projective scalar-action criterion for the scalarity step.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### Uniqueness up to phase, `projMap` vocabulary -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma linearEquiv_smul_eq_projMap (e : E ≃ₗᵢ[ℂ] E) (p : ℙ ℂ E) :
    e.toLinearEquiv • p = projMap e p := rfl

/-- **Wigner uniqueness (unitary branch).** Two linear isometry equivalences inducing the same
ray map differ by a global unit-modulus phase. Their composite `e₂ ∘ e₁⁻¹` fixes every ray, so
Tau Ceti's scalar-action criterion gives the phase, and preservation of norms gives its modulus. -/
theorem exists_unit_smul_of_projMap_eq (e₁ e₂ : E ≃ₗᵢ[ℂ] E)
    (h : ∀ p : ℙ ℂ E, projMap e₁ p = projMap e₂ p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v : E, e₂ v = c • e₁ v := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, norm_one, fun v => Subsingleton.elim _ _⟩
  let composite := e₁.symm.trans e₂
  have fixes : ∀ p : ℙ ℂ E, composite.toLinearEquiv • p = p := by
    intro p
    rw [linearEquiv_smul_eq_projMap, projMap_trans, Function.comp_apply,
      ← h (projMap e₁.symm p), projMap_symm_projMap]
  obtain ⟨c, hc⟩ := (TauCeti.Projectivization.forall_smul_eq_iff_exists_smul
    composite.toLinearEquiv).mp fixes
  have proportional (v : E) : e₂ v = c • e₁ v := by
    have hv := hc (e₁ v)
    change e₂ (e₁.symm (e₁ v)) = c • e₁ v at hv
    rwa [e₁.symm_apply_apply] at hv
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have modulus := congrArg norm (proportional v)
  rw [e₂.norm_map, norm_smul, e₁.norm_map] at modulus
  refine ⟨c, mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) ?_, proportional⟩
  simpa only [one_mul] using modulus.symm

end General

/-! ### The antiunitary branch -/

section Antiunitary

variable {N : ℕ}

/-- `conjVec` is an involution: coordinatewise double conjugation is the
identity. -/
lemma conjVec_conjVec (ψ : EuclideanSpace ℂ (Fin N)) :
    conjVec (conjVec ψ) = ψ := by
  ext i
  rw [conjVec_ofLp, conjVec_ofLp, Complex.conj_conj]

/-- **`conjProj` is an involution** on `ℂℙ^{N-1}`: conjugating the ray twice
returns the ray (hence `conjProj` is surjective — the fact the antiunitary
uniqueness reduction needs). -/
theorem conjProj_conjProj (p : ℙ ℂ (EuclideanSpace ℂ (Fin N))) :
    conjProj (conjProj p) = p := by
  -- The rep of `conjProj p` is a scalar multiple of `conjVec p.rep`.
  have h1 : Projectivization.mk ℂ ((conjProj p).rep) (conjProj p).rep_ne_zero
      = Projectivization.mk ℂ (conjVec p.rep) (conjVec_ne_zero p.rep_ne_zero) := by
    rw [Projectivization.mk_rep]
    rfl
  rw [Projectivization.mk_eq_mk_iff'] at h1
  obtain ⟨a, ha⟩ := h1
  -- ha : a • conjVec p.rep = (conjProj p).rep
  change Projectivization.mk ℂ (conjVec ((conjProj p).rep))
      (conjVec_ne_zero (conjProj p).rep_ne_zero) = p
  conv_rhs => rw [← p.mk_rep]
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨starRingEnd ℂ a, ?_⟩
  rw [← ha, conjVec_smul, conjVec_conjVec]

/-- **Wigner uniqueness (antiunitary branch).** Two linear isometry
equivalences inducing the same antiunitary ray map (`projMap e ∘ conjProj`,
the shape of `wigner_rigidity`'s second disjunct) are equal up to a global
unit-modulus phase. Reduces to the unitary branch through the involutivity of
`conjProj`. -/
theorem exists_unit_smul_of_projMap_conjProj_eq
    (e₁ e₂ : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (h : ∀ p : ℙ ℂ (EuclideanSpace ℂ (Fin N)),
      projMap e₁ (conjProj p) = projMap e₂ (conjProj p)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, e₂ v = c • e₁ v := by
  refine exists_unit_smul_of_projMap_eq e₁ e₂ fun q => ?_
  have hq := h (conjProj q)
  rwa [conjProj_conjProj] at hq

end Antiunitary

end Projectivization
