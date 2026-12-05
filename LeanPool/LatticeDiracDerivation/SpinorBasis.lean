/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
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

/-- Certificate for the four native spinor basis states. -/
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
