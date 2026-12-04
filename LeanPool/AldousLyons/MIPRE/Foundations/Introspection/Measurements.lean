/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.Commutation
public import LeanPool.AldousLyons.MIPRE.Foundations.PVM

/-! # Projective sampling and joint hiding measurements -/

@[expose] public section

noncomputable section

namespace MIPRE.Introspection

open Finset Weyl

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : ℕ}

theorem weyl_projectors_isPVM
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ) (hw : IsWeylFamily w) :
    IsPVM (proj w) where
  isSelfAdjoint a := proj_conjTranspose hw a
  idem a := by rw [proj_mul_proj hw, ite_eq_left rfl]
  sum_eq_one := sum_proj hw

/-- Reading any linear map of a Weyl eigenbasis outcome is a projective measurement. -/
theorem linear_measurement_isPVM
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ) (hw : IsWeylFamily w)
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) : IsPVM (synOf w L) :=
  (weyl_projectors_isPVM w hw).coarse L

/-- Jointly reading two commuting projective measurements gives a projective measurement. -/
theorem joint_measurement_isPVM {ι A B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Fintype B]
    (P : A → Matrix ι ι ℂ) (Q : B → Matrix ι ι ℂ) (hP : IsPVM P) (hQ : IsPVM Q)
    (hc : ∀ a b, Commute (P a) (Q b)) : IsPVM (fun ab : A × B => P ab.1 * Q ab.2) where
  isSelfAdjoint ab := by
    rw [Matrix.conjTranspose_mul, hP.isSelfAdjoint, hQ.isSelfAdjoint]
    exact (hc ab.1 ab.2).eq.symm
  idem ab := by
    rw [mul_assoc, ← mul_assoc (Q ab.2), (hc ab.1 ab.2).eq.symm,
      mul_assoc (P ab.1), hQ.idem, ← mul_assoc, hP.idem]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hQ.sum_eq_one, mul_one]
    exact hP.sum_eq_one

/-- The sampling and hiding readouts used by the honest introspection strategy form a PVM. -/
theorem sampling_hiding_isPVM
    (L R : (Fin n → F) →ₗ[F] (Fin n → F)) (hLR : CL.perp R.ker ≤ L.ker) :
    IsPVM (fun ab : (Fin n → F) × (Fin n → F) => synOf wZ L ab.1 * synOf wX R ab.2) :=
  joint_measurement_isPVM _ _ (linear_measurement_isPVM wZ isWeylFamily_wZ L)
    (linear_measurement_isPVM wX isWeylFamily_wX R) (linear_measurements_commute L R hLR)

end MIPRE.Introspection

end

end
