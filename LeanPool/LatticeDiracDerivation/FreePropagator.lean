/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.GordonIdentity

/-!
# free momentum-space resolvent

The inverse is proved away from the free pole.  This is an algebraic Green
operator for the derived free Hamiltonian, not an interacting propagator.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

def freeSpinorFreeResolvent
    (energy mass px py pz : ℂ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    (energy * z component +
      cubicalStandardHamiltonian mass px py pz z component) /
      (energy ^ 2 - (mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2))

def freeSpinorFreeDiracOperator
    (energy mass px py pz : ℂ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    energy * z component -
      cubicalStandardHamiltonian mass px py pz z component

theorem free_spinor_free_resolvent_is_right_inverse
    (energy mass px py pz : ℂ)
    (hoff : energy ^ 2 - (mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) ≠ 0)
    (z : CubicalCell4) :
    freeSpinorFreeDiracOperator energy mass px py pz
        (freeSpinorFreeResolvent energy mass px py pz z) = z := by
  funext component
  fin_cases component <;>
    simp [freeSpinorFreeDiracOperator, freeSpinorFreeResolvent,
      cubicalStandardHamiltonian, cubicalStandardSpatial,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    field_simp [hoff] <;> ring_nf <;>
    norm_num [Complex.I_sq] <;> ring

theorem free_spinor_free_resolvent_is_left_inverse
    (energy mass px py pz : ℂ)
    (hoff : energy ^ 2 - (mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) ≠ 0)
    (z : CubicalCell4) :
    freeSpinorFreeResolvent energy mass px py pz
        (freeSpinorFreeDiracOperator energy mass px py pz z) = z := by
  funext component
  fin_cases component <;>
    simp [freeSpinorFreeDiracOperator, freeSpinorFreeResolvent,
      cubicalStandardHamiltonian, cubicalStandardSpatial,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    field_simp [hoff] <;> ring_nf <;>
    norm_num [Complex.I_sq] <;> ring

structure FreePropagatorCertificate : Prop where
  rightInverse : ∀ energy mass px py pz,
    energy ^ 2 - (mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) ≠ 0 → ∀ z,
      freeSpinorFreeDiracOperator energy mass px py pz
          (freeSpinorFreeResolvent energy mass px py pz z) = z
  leftInverse : ∀ energy mass px py pz,
    energy ^ 2 - (mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) ≠ 0 → ∀ z,
      freeSpinorFreeResolvent energy mass px py pz
          (freeSpinorFreeDiracOperator energy mass px py pz z) = z

theorem free_spinor_free_propagator : FreePropagatorCertificate where
  rightInverse := free_spinor_free_resolvent_is_right_inverse
  leftInverse := free_spinor_free_resolvent_is_left_inverse

end
end LeanDirac
