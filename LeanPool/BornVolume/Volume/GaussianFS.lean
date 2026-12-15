/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary matrices preserve the Euclidean norm on `ℂ^N`

`Matrix.toEuclideanLin` of a unitary matrix preserves the norm. Used for the unitary invariance
of the Gaussian measure on `ℂ^N`.
-/

@[expose] public section

open Matrix

namespace BornVolume

variable {N : ℕ}

/-- A unitary matrix's `toEuclideanLin` action preserves the Euclidean norm
(`‖U v‖ = ‖v‖`), from `Uᴴ U = 1`. -/
lemma unitary_norm_preserving (U : Matrix.unitaryGroup (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) :
    ‖(Matrix.toEuclideanLin U.val) v‖ = ‖v‖ := by
  have hUU : U.valᴴ * U.val = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self U
  have hL : ∀ (w : Fin N → ℂ), ∑ i, ‖w i‖ ^ 2 = (star w ⬝ᵥ w).re := by
    intro w
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have key : star (U.val *ᵥ WithLp.ofLp v) ⬝ᵥ (U.val *ᵥ WithLp.ofLp v)
      = star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU,
        Matrix.one_mulVec]
  have hsq : ‖(Matrix.toEuclideanLin U.val) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ i, ‖(U.val *ᵥ WithLp.ofLp v) i‖ ^ 2 = ∑ i, ‖WithLp.ofLp v i‖ ^ 2
    rw [hL (U.val *ᵥ WithLp.ofLp v), hL (WithLp.ofLp v), key]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end BornVolume
