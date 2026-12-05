/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.FreeSpinorFramework

/-!
# complete orthonormal spinor basis
-/

@[expose] public section


namespace LeanDirac

noncomputable section

theorem free_spinor_standard_basis_orthonormal (i j : Fin 4) :
    cubicalCell4Inner (standardCell4Basis i) (standardCell4Basis j) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [cubicalCell4Inner, standardCell4Basis]

theorem free_spinor_standard_basis_resolves (z : CubicalCell4) :
    (fun component =>
      ∑ i : Fin 4, z i * standardCell4Basis i component) = z := by
  funext component
  fin_cases component <;>
    simp [standardCell4Basis]

structure SpinorBasisCertificate : Prop where
  orthonormal : ∀ i j : Fin 4,
    cubicalCell4Inner (standardCell4Basis i) (standardCell4Basis j) =
      if i = j then 1 else 0
  resolves : ∀ z : CubicalCell4,
    (fun component =>
      ∑ i : Fin 4, z i * standardCell4Basis i component) = z

theorem free_spinor_spinor_basis : SpinorBasisCertificate where
  orthonormal := free_spinor_standard_basis_orthonormal
  resolves := free_spinor_standard_basis_resolves

end
end LeanDirac
