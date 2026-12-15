/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool contributors for integration and the pinned toolchain. -/

module

public import LeanPool.WignerRays.WignerUniqueness

/-!
# Phase rigidity: unitaries with the same projective action differ by a phase

Two matrix unitaries acting identically on every point of complex projective
space are equal up to a global unit-modulus scalar (a "phase"). This is the
uniqueness half of the projective-representation dictionary: the kernel of
`U(N) → PU(N)` is the circle `U(1) · 1`.

## Main results

- `Matrix.UnitaryGroup.unit_smul_mem` : a unit-modulus scalar multiple of a
  unitary matrix is unitary (the circle acts on `unitaryGroup (Fin N) ℂ`).
- `Projectivization.smul_eq_smul_of_eq_smul` : unitaries whose matrices
  differ by a scalar act identically on `ℙ ℂ (EuclideanSpace ℂ (Fin N))`
  (scalars act trivially on rays).
- `Projectivization.exists_unit_smul_of_smul_eq_smul` (**phase rigidity**):
  conversely, if `A • p = B • p` for every projective point `p`, then
  `A = c • B` as matrices for some `c : ℂ` with `‖c‖ = 1`.

The matrix rigidity result transports `Projectivization.exists_unit_smul_of_projMap_eq`
through the action of unitary matrices on Euclidean space.

*Provenance:* adapted from `zblore/wigner-lean` at
`5f5c8784bdc789cf846073f80e2e23997475e52a`, originally from
`zblore/csd-lean4` (`0d713bee`). This port
transports the isometry uniqueness result through the unitary matrix action.

## Tags

projectivization, unitary group, projective representation, phase, rigidity
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization
open Matrix

namespace Matrix.UnitaryGroup

variable {N : ℕ}

/-- A unit-modulus scalar multiple of a unitary matrix is unitary: the circle
`U(1)` acts on `unitaryGroup (Fin N) ℂ` by scalar multiplication. -/
theorem unit_smul_mem {c : ℂ} (hc : ‖c‖ = 1) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    c • M ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM ⊢
  rw [star_smul, smul_mul_smul_comm, hM]
  have hcc : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hc, one_pow, Complex.ofReal_one]
  rw [hcc, one_smul]

end Matrix.UnitaryGroup

namespace Projectivization

variable {N : ℕ}

/-- Unitaries whose matrices differ by a scalar act identically on
projective space: scalars act trivially on rays. This is the easy (descent)
direction of phase rigidity. (No nonzero hypothesis on `c` is needed: for
`N ≥ 1` a unitary is nonzero, so `c = 0` is vacuous, and for `N = 0` the
statement is trivial.) -/
theorem smul_eq_smul_of_eq_smul {c : ℂ}
    {A B : Matrix.unitaryGroup (Fin N) ℂ}
    (hAB : (A : Matrix (Fin N) (Fin N) ℂ) = c • (B : Matrix (Fin N) (Fin N) ℂ))
    (p : ℙ ℂ (EuclideanSpace ℂ (Fin N))) :
    A • p = B • p := by
  conv_lhs => rw [← p.mk_rep]
  conv_rhs => rw [← p.mk_rep]
  rw [smul_mk_eq_mk_toEuclideanLin A p.rep_ne_zero,
    smul_mk_eq_mk_toEuclideanLin B p.rep_ne_zero,
    mk_eq_mk_iff']
  refine ⟨c, ?_⟩
  rw [hAB, map_smul, LinearMap.smul_apply]

private noncomputable def matrixIsometry (A : Matrix.unitaryGroup (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) where
  toLinearEquiv := Matrix.UnitaryGroup.toEuclideanLinearEquiv A
  norm_map' := norm_toEuclideanLin_unitary A

private lemma projMap_matrixIsometry (A : Matrix.unitaryGroup (Fin N) ℂ)
    (p : ℙ ℂ (EuclideanSpace ℂ (Fin N))) : projMap (matrixIsometry A) p = A • p := rfl

/-- **Phase rigidity.** Two unitaries acting identically on each complex projective point differ
by a global unit-modulus phase. -/
theorem exists_unit_smul_of_smul_eq_smul
    (A B : Matrix.unitaryGroup (Fin N) ℂ)
    (h : ∀ p : ℙ ℂ (EuclideanSpace ℂ (Fin N)), A • p = B • p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (A : Matrix (Fin N) (Fin N) ℂ) = c • (B : Matrix (Fin N) (Fin N) ℂ) := by
  obtain ⟨c, hc, hmul⟩ := exists_unit_smul_of_projMap_eq (matrixIsometry B) (matrixIsometry A)
    (fun p => by simpa only [projMap_matrixIsometry] using (h p).symm)
  refine ⟨c, hc, Matrix.toEuclideanLin.injective ?_⟩
  rw [map_smul]
  exact LinearMap.ext hmul

end Projectivization
